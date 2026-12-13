"""Alerta meteorológica por eventos extremos en la Comunidad Valenciana.

Diseñado para ejecutarse periódicamente vía systemd timer en un servidor
siempre encendido. Persiste un fichero JSON con el estado de cada condición
vigilada para saber qué ya se notificó, qué cambió y qué se resolvió.

Por qué varios puntos y no solo "Valencia capital"
----------------------------------------------------
El riesgo real de una DANA casi nunca es "llueve donde vivo": en el
episodio de octubre de 2024, la lluvia extrema cayó tierra adentro (Chiva,
Utiel-Requena) y la riada llegó horas después a los pueblos de la huerta
sur (Paiporta, Catarroja...) cuando allí ya no llovía con fuerza. Por eso
este script vigila una rejilla de puntos que cubre el interior (cabeceras
de cuencas) además de la costa, no un único punto.

Dos señales distintas por punto, combinadas
---------------------------------------------
1. Intensidad por hora (lluvia/viento "fuertes" en una hora concreta).
2. Acumulado en una ventana móvil de 24h — esto es lo que de verdad
   predice una riada: 90mm repartidos en 24h son mucho más peligrosos
   que 20mm en una hora puntual, aunque el pico horario no dispare nada.

AEMET: dos fuentes independientes, con mensajes SEPARADOS a propósito
------------------------------------------------------------------------
  (a) Feeds RSS públicos por provincia — SIN API key ni registro.
      Verificado contra el feed real de Valencia el 2026-11-17: formato
      exacto del título es "Aviso. Nivel <color>. <fenómeno>. <zona>".
  (b) API oficial avisos_cap (requiere API key gratuita de AEMET
      OpenData). El campo <severity> se traduce a color con la tabla
      oficial de AEMET (METEOALERTA_ANX3_CAP.pdf, pág. 5):
      Minor=verde, Moderate=amarillo, Severe=naranja, Extreme=rojo.

Cada fuente manda su propio mensaje de Telegram, con un margen de tiempo
entre una y otra (AEMET_SOURCE_STAGGER_SECONDS) — así, si ambas detectan
el mismo aviso, se puede comprobar que las dos entidades lo categorizan
igual, en vez de fundirlo todo en un único mensaje.

Ciclo de vida de un aviso (igual para RSS y para API, cada una por su
cuenta), para no tener que elegir entre "avisar sin parar" y "avisar una
vez y luego callarse aunque la cosa siga activa":
  - NUEVO: la primera vez que aparece con severidad >= AEMET_MIN_SEVERITY.
  - ACTUALIZACIÓN: si cambia de nivel (p.ej. rojo -> naranja), se notifica
    el cambio exacto, al momento, sin esperar al siguiente recordatorio.
  - SIGUE ACTIVO: si no cambia, se recuerda cada AEMET_REPEAT_INTERVAL_HOURS
    (por defecto 4h) en vez de en cada ejecución (cada 30 min).
  - RESUELTO: en cuanto el aviso deja de aparecer en el feed/API.

Solo se empuja a Telegram nivel naranja/rojo por defecto — amarillo es
muy frecuente (había 4 avisos amarillos activos en la prueba real) y
avisar de cada uno sería ruido, no señal. Una vez algo entra en
seguimiento por haber llegado a naranja/rojo, sigue vigilado aunque baje
de nivel, para poder avisar también de la bajada y de la resolución.

Dos cadencias desacopladas en una sola ejecución
---------------------------------------------------
El timer de systemd puede correr cada 10 min (en vez de cada 30) para que
el margen del "SIGUE ACTIVO" sea más corto en situación roja. Pero
consultar Open-Meteo cada 10 min para 8 puntos no aporta nada (el
pronóstico no cambia tan rápido) y solo gastaría cuota sin necesidad. Por
eso AEMET (barato: RSS/API) se revisa en TODAS las ejecuciones, mientras
que la rejilla de Open-Meteo solo se consulta de verdad cada
POINTS_CHECK_INTERVAL_MINUTES (30 por defecto) — el resto de ejecuciones
reutiliza el resultado anterior sin hacer ninguna llamada nueva.
"""
from __future__ import annotations

import argparse
import base64
import datetime as dt
import html
import json
import logging
import os
import re
import sys
import tarfile
import time
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from io import BytesIO
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import requests

from notify import TelegramNotifyError, send_telegram_message

logger = logging.getLogger("weather_alert")

_OPEN_METEO_URL = "https://api.open-meteo.com/v1/forecast"
_STATE_FILE_DEFAULT = Path(__file__).parent / ".last_alert_state.json"
_ACCUM_WINDOW_HOURS = 24

# --- Vía (a): feeds RSS públicos de AEMET por provincia — sin API key.
# Verificados contra la web real de AEMET el 2026-11-17.
_AEMET_RSS_FEEDS: Dict[str, str] = {
    "Valencia": "https://www.aemet.es/documentos_d/eltiempo/prediccion/avisos/rss/CAP_AFAP7746_RSS.xml",
    "Alicante": "https://www.aemet.es/documentos_d/eltiempo/prediccion/avisos/rss/CAP_AFAP7703_RSS.xml",
    "Castellón": "https://www.aemet.es/documentos_d/eltiempo/prediccion/avisos/rss/CAP_AFAP7712_RSS.xml",
}

# Título real observado: "Aviso. Nivel amarillo. Vientos. Interior norte de Valencia"
_TITLE_RE = re.compile(r"^Aviso\.\s*Nivel\s+(\w+)\.\s*(.+?)\.\s*(.+?)\.?$", re.IGNORECASE)
_SEVERITY_ORDER = {"verde": 0, "amarillo": 1, "naranja": 2, "rojo": 3}

# --- Vía (b): API oficial avisos_cap (requiere API key de AEMET OpenData).
# Código de área AEMET 77 = Comunitat Valenciana (61 = Andalucía; tabla oficial en
# https://www.aemet.es/es/rss_info/avisos/esp, verificada el 2026-11-18).
_AEMET_API_URL = "https://opendata.aemet.es/opendata/api/avisos_cap/ultimoelaborado/area/77"
_AEMET_PROVINCE_NAMES_VALENCIANA = ("valencia", "alicante", "castellón", "castellon", "alacant", "castelló")

# Tabla oficial AEMET (METEOALERTA_ANX3_CAP.pdf, pág. 5): <severity> CAP -> color.
_CAP_SEVERITY_TO_COLOR = {
    "minor": "verde",
    "moderate": "amarillo",
    "severe": "naranja",
    "extreme": "rojo",
}

# Rejilla por defecto: interior (cabeceras de cuenca, zonas de riada en 2024)
# + costa, cubriendo las tres provincias de la Comunidad Valenciana.
_DEFAULT_POINTS: List[Tuple[str, float, float]] = [
    ("Valencia capital", 39.4699, -0.3763),
    ("Chiva (cuenca Barranco del Poyo, interior)", 39.4675, -0.7238),
    ("Requena-Utiel (cabecera del Turia, interior)", 39.4886, -1.1066),
    ("Alzira / Ribera del Júcar", 39.1497, -0.4453),
    ("Ontinyent (Vall d'Albaida, zona inundable)", 38.8225, -0.6066),
    ("Gandía (costa sur)", 38.9665, -0.1817),
    ("Castellón de la Plana (costa norte)", 39.9864, -0.0513),
    ("Alicante (costa sur)", 38.3452, -0.4810),
]

_INLAND_POINT_NAMES = {
    "Chiva (cuenca Barranco del Poyo, interior)",
    "Requena-Utiel (cabecera del Turia, interior)",
    "Ontinyent (Vall d'Albaida, zona inundable)",
}


@dataclass(frozen=True)
class Config:
    telegram_token: str
    telegram_chat_id: str
    points: List[Tuple[str, float, float]]
    rain_threshold_mm_h: float
    wind_threshold_kmh: float
    accum_threshold_mm_24h: float
    forecast_hours: int
    state_file: Path
    aemet_min_severity: str
    aemet_api_key: Optional[str]
    aemet_repeat_interval_hours: float
    aemet_source_stagger_seconds: float
    points_check_interval_minutes: float
    # Varios modelos meteorológicos distintos para la misma previsión: si uno se
    # equivoca o no devuelve datos, los otros siguen cubriendo. "" = solo el
    # modelo por defecto de Open-Meteo.
    open_meteo_models: Tuple[str, ...] = ("ecmwf_ifs025", "icon_seamless", "gfs_seamless")
    # Caudal previsto de ríos (Open-Meteo Flood API / GloFAS, ~5 km).
    flood_enabled: bool = True
    flood_ratio_threshold: float = 5.0  # pico previsto >= N veces la mediana de los últimos 30 días
    flood_min_discharge_m3s: float = 20.0  # ...y además al menos este caudal (evita falsos positivos en ríos casi secos)
    # Avisar si una fuente lleva N ejecuciones seguidas fallando (silencio != "todo bien").
    source_failure_alert_after: int = 3
    # Viento: nº mínimo de modelos que deben superar el umbral. La lluvia no lo
    # necesita (basta 1 modelo: en una riada interesa la máxima sensibilidad).
    min_models_agree_wind: int = 2
    # SAIH Júcar (Confederación Hidrográfica): lluvia MEDIDA en ~180 pluviómetros de la
    # cuenca, incluidas las cabeceras (Cuenca, Teruel, Albacete). Es lo que ya ha caído,
    # no una previsión. Umbrales orientativos SIN calibrar (mm medidos en esa ventana).
    saih_enabled: bool = False  # desactivado: el WAF de la CHJ rechaza al script (ver README)
    saih_rain_1h_mm: float = 40.0
    saih_rain_12h_mm: float = 100.0
    saih_rain_24h_mm: float = 150.0
    saih_max_staleness_minutes: float = 60.0  # dato más reciente más viejo que esto => fuente degradada
    # Caudales medidos (aforos y salidas de embalse): umbrales OFICIALES de cada estación
    # (bajo/medio/alto, vienen en la propia página). Se avisa a partir de este nivel.
    saih_caudal_min_level: str = "bajo"
    # Embalses: % de llenado (volumen / volumen a nivel máximo normal) que dispara aviso.
    saih_embalse_fill_pct: float = 90.0
    saih_embalse_fill_crit_pct: float = 98.0
    saih_user_agent: str = "weather-alert/1.0 (alertas personales; contacto: el propietario del bot)"
    # AEMET observaciones (estaciones meteorológicas, lluvia MEDIDA; usa la misma AEMET_API_KEY).
    # "off" = no se consulta; "log" = se consulta y se resume en el log, SIN avisar (modo de
    # validación); "notify" = además avisa por Telegram. Umbrales orientativos SIN calibrar.
    aemet_obs_mode: str = "log"
    aemet_obs_radius_km: float = 60.0  # solo estaciones a menos de esta distancia de algún punto vigilado
    aemet_obs_rain_1h_mm: float = 30.0
    aemet_obs_rain_12h_mm: float = 100.0
    aemet_obs_max_staleness_minutes: float = 180.0  # AEMET publica con retraso; más viejo que esto => degradada
    # Cadencia hacia AEMET (su API devuelve 429 si se abusa): los relojes externos pueden disparar el
    # workflow cada ~3 min para que ALGUNA ejecución ocurra siempre, pero AEMET se consulta solo así:
    aemet_api_interval_minutes: float = 10.0  # avisos (API)
    aemet_obs_interval_minutes: float = 30.0  # observaciones: son datos horarios


class ConfigError(RuntimeError):
    """Falta o es inválida una variable de entorno obligatoria."""


_CAUDAL_LEVELS = ("bajo", "medio", "alto")  # umbrales oficiales del SAIH: nivel 1, 2, 3


def _parse_caudal_level(raw: str) -> str:
    level = raw.strip().lower()
    if level not in _CAUDAL_LEVELS:
        raise RuntimeError(f"SAIH_CAUDAL_MIN_LEVEL debe ser uno de {', '.join(_CAUDAL_LEVELS)} (recibido: {raw!r})")
    return level


_AEMET_OBS_MODES = ("off", "log", "notify")


def _parse_obs_mode(raw: str) -> str:
    mode = raw.strip().lower()
    if mode not in _AEMET_OBS_MODES:
        raise ConfigError(f"AEMET_OBS_MODE debe ser uno de {', '.join(_AEMET_OBS_MODES)} (recibido: {raw!r})")
    return mode


def _get_env(name: str, *, required: bool = True, default: Optional[str] = None) -> str:
    value = os.environ.get(name, default)
    # Un .env editado en Windows trae CRLF y systemd/el shell dejan un "\r" al final del
    # valor: rompe cabeceras HTTP (AEMET devolvia 401) y URLs (Telegram). Se limpia aqui.
    if value is not None:
        value = value.strip()
    if required and not value:
        raise ConfigError(f"Falta la variable de entorno obligatoria: {name}")
    return value or ""


def _parse_points(raw: str) -> List[Tuple[str, float, float]]:
    """Parsea WEATHER_POINTS="Nombre:lat:lon,Nombre2:lat:lon,...". Vacío => puntos por defecto."""
    if not raw:
        return _DEFAULT_POINTS
    points: List[Tuple[str, float, float]] = []
    for chunk in raw.split(","):
        name, lat_str, lon_str = chunk.rsplit(":", 2)
        points.append((name.strip(), float(lat_str), float(lon_str)))
    if not points:
        raise ConfigError("WEATHER_POINTS está definida pero no contiene ningún punto válido")
    return points


def load_config() -> Config:
    return Config(
        telegram_token=_get_env("TELEGRAM_BOT_TOKEN"),
        telegram_chat_id=_get_env("TELEGRAM_CHAT_ID"),
        points=_parse_points(_get_env("WEATHER_POINTS", required=False)),
        rain_threshold_mm_h=float(_get_env("RAIN_THRESHOLD_MM_H", default="15", required=False)),
        wind_threshold_kmh=float(_get_env("WIND_THRESHOLD_KMH", default="60", required=False)),
        accum_threshold_mm_24h=float(_get_env("ACCUM_RAIN_THRESHOLD_MM_24H", default="100", required=False)),
        forecast_hours=int(_get_env("FORECAST_HOURS", default="48", required=False)),
        state_file=Path(_get_env("STATE_FILE", default=str(_STATE_FILE_DEFAULT), required=False)),
        aemet_min_severity=_get_env("AEMET_MIN_SEVERITY", default="naranja", required=False),
        aemet_api_key=_get_env("AEMET_API_KEY", required=False) or None,
        aemet_repeat_interval_hours=float(_get_env("AEMET_REPEAT_INTERVAL_HOURS", default="4", required=False)),
        aemet_source_stagger_seconds=float(_get_env("AEMET_SOURCE_STAGGER_SECONDS", default="120", required=False)),
        points_check_interval_minutes=float(_get_env("POINTS_CHECK_INTERVAL_MINUTES", default="30", required=False)),
        open_meteo_models=tuple(
            m.strip()
            for m in _get_env("OPEN_METEO_MODELS", default="ecmwf_ifs025,icon_seamless,gfs_seamless", required=False).split(",")
            if m.strip()
        ),
        flood_enabled=_get_env("FLOOD_ENABLED", default="true", required=False).strip().lower() in ("1", "true", "yes", "si", "sí"),
        flood_ratio_threshold=float(_get_env("FLOOD_RATIO_THRESHOLD", default="5", required=False)),
        flood_min_discharge_m3s=float(_get_env("FLOOD_MIN_DISCHARGE_M3S", default="20", required=False)),
        source_failure_alert_after=int(_get_env("SOURCE_FAILURE_ALERT_AFTER", default="3", required=False)),
        min_models_agree_wind=int(_get_env("MIN_MODELS_AGREE_WIND", default="2", required=False)),
        saih_enabled=_get_env("SAIH_ENABLED", default="false", required=False).strip().lower() in ("1", "true", "yes", "si", "sí"),
        saih_rain_1h_mm=float(_get_env("SAIH_RAIN_1H_MM", default="40", required=False)),
        saih_rain_12h_mm=float(_get_env("SAIH_RAIN_12H_MM", default="100", required=False)),
        saih_rain_24h_mm=float(_get_env("SAIH_RAIN_24H_MM", default="150", required=False)),
        saih_max_staleness_minutes=float(_get_env("SAIH_MAX_STALENESS_MINUTES", default="60", required=False)),
        saih_caudal_min_level=_parse_caudal_level(_get_env("SAIH_CAUDAL_MIN_LEVEL", default="bajo", required=False)),
        saih_embalse_fill_pct=float(_get_env("SAIH_EMBALSE_FILL_PCT", default="90", required=False)),
        saih_embalse_fill_crit_pct=float(_get_env("SAIH_EMBALSE_FILL_CRIT_PCT", default="98", required=False)),
        saih_user_agent=_get_env(
            "SAIH_USER_AGENT",
            default="weather-alert/1.0 (alertas personales; contacto: el propietario del bot)",
            required=False,
        ),
        aemet_obs_mode=_parse_obs_mode(_get_env("AEMET_OBS_MODE", default="log", required=False)),
        aemet_obs_radius_km=float(_get_env("AEMET_OBS_RADIUS_KM", default="60", required=False)),
        aemet_obs_rain_1h_mm=float(_get_env("AEMET_OBS_RAIN_1H_MM", default="30", required=False)),
        aemet_obs_rain_12h_mm=float(_get_env("AEMET_OBS_RAIN_12H_MM", default="100", required=False)),
        aemet_obs_max_staleness_minutes=float(_get_env("AEMET_OBS_MAX_STALENESS_MINUTES", default="180", required=False)),
        aemet_api_interval_minutes=float(_get_env("AEMET_API_INTERVAL_MINUTES", default="10", required=False)),
        aemet_obs_interval_minutes=float(_get_env("AEMET_OBS_INTERVAL_MINUTES", default="30", required=False)),
    )


def fetch_forecast(lat: float, lon: float, models: Tuple[str, ...] = ()) -> dict:
    params = {
        "latitude": lat,
        "longitude": lon,
        "hourly": "precipitation,windspeed_10m",
        "forecast_days": 3,
        "timezone": "Europe/Madrid",
    }
    if models:
        # Con varios modelos Open-Meteo devuelve una serie por modelo, con el
        # nombre del modelo como sufijo (p.ej. precipitation_icon_seamless).
        params["models"] = ",".join(models)
    response = requests.get(_OPEN_METEO_URL, params=params, timeout=15)
    response.raise_for_status()
    return response.json()


_OPEN_METEO_FLOOD_URL = "https://flood-api.open-meteo.com/v1/flood"
_FLOOD_PAST_DAYS = 30
_FLOOD_FORECAST_DAYS = 5


def fetch_flood(lat: float, lon: float) -> dict:
    """Caudal diario (m³/s) de GloFAS vía Open-Meteo: 30 días pasados + 5 de previsión."""
    params = {
        "latitude": lat,
        "longitude": lon,
        "daily": "river_discharge",
        "past_days": _FLOOD_PAST_DAYS,
        "forecast_days": _FLOOD_FORECAST_DAYS,
    }
    response = requests.get(_OPEN_METEO_FLOOD_URL, params=params, timeout=15)
    response.raise_for_status()
    return response.json()


def find_flood_alert_for_point(name: str, flood: dict, cfg: Config) -> Optional[str]:
    """Alerta si el caudal previsto se dispara respecto a lo habitual de los últimos 30 días.

    Los umbrales (ratio y mínimo absoluto) son una primera aproximación SIN calibrar:
    GloFAS tiene ~5 km de resolución y no ve bien barrancos pequeños. Úsalo como
    señal complementaria para ríos grandes (Turia, Júcar), no como sustituto de AEMET.
    """
    daily = flood.get("daily", {})
    times = daily.get("time", [])
    values = daily.get("river_discharge", [])
    if not times or not values or len(times) != len(values):
        return None

    pairs = list(zip(times, values))
    past = [v for _, v in pairs[:_FLOOD_PAST_DAYS] if v is not None]
    future = [(t, v) for t, v in pairs[_FLOOD_PAST_DAYS:] if v is not None]
    if not past or not future:
        return None

    baseline = sorted(past)[len(past) // 2]  # mediana de los últimos 30 días
    peak_day, peak = max(future, key=lambda tv: tv[1])
    ratio = peak / baseline if baseline > 0 else float("inf")

    if peak >= cfg.flood_min_discharge_m3s and ratio >= cfg.flood_ratio_threshold:
        ratio_txt = "∞" if ratio == float("inf") else f"{int(ratio)}"
        return (
            f"🌊 {name}: caudal de río previsto muy por encima de lo habitual "
            f"(~{int(round(peak, -1)) or int(peak)} m³/s el {peak_day}, ≥{ratio_txt}× la mediana de 30 días)"
        )
    return None


def _rolling_accumulated_max(values: List[Optional[float]], window: int) -> float:
    """Mayor suma acumulada en cualquier ventana de `window` horas consecutivas."""
    clean = [v or 0.0 for v in values]
    if len(clean) < window:
        return sum(clean)
    return max(sum(clean[i : i + window]) for i in range(len(clean) - window + 1))


def extract_model_series(hourly: dict, limit: int) -> Dict[str, Tuple[List[Optional[float]], List[Optional[float]]]]:
    """Devuelve {modelo: (lluvias, vientos)} para cada modelo que SÍ trajo datos.

    Soporta tanto la respuesta de un único modelo (clave "precipitation", se llama
    "default") como la de varios (claves "precipitation_<modelo>"). Un modelo cuyo
    array de lluvia es todo null se descarta: no aporta nada y no debe contar
    como "modelo que opina".
    """
    series: Dict[str, Tuple[List[Optional[float]], List[Optional[float]]]] = {}
    for key, values in hourly.items():
        if key == "precipitation":
            model, wind_key = "default", "windspeed_10m"
        elif key.startswith("precipitation_"):
            model = key[len("precipitation_"):]
            wind_key = f"windspeed_10m_{model}"
        else:
            continue
        rains = list(values)[:limit]
        if not rains or all(v is None for v in rains):
            continue
        series[model] = (rains, list(hourly.get(wind_key, []))[:limit])
    return series


def find_alerts_for_point(name: str, forecast: dict, cfg: Config) -> List[str]:
    hourly = forecast.get("hourly", {})
    times = hourly.get("time", [])[: cfg.forecast_hours]
    series = extract_model_series(hourly, cfg.forecast_hours)
    if not series:
        return []

    total_models = len(series)
    # Con varios modelos se avisa si ALGUNO supera el umbral (más sensible, que es
    # lo que se busca en una alerta de seguridad), indicando cuántos coinciden.
    def agree(n: int) -> str:
        return f" [{n}/{total_models} modelos]" if total_models > 1 else ""

    alerts: List[str] = []
    is_inland = name in _INLAND_POINT_NAMES

    for i, t in enumerate(times):
        rains_i = [r[i] for r, _ in series.values() if i < len(r) and r[i] is not None]
        winds_i = [w[i] for _, w in series.values() if i < len(w) and w[i] is not None]
        if rains_i and max(rains_i) >= cfg.rain_threshold_mm_h:
            n = sum(1 for v in rains_i if v >= cfg.rain_threshold_mm_h)
            alerts.append(f"🌧️ {name}: lluvia fuerte prevista ({max(rains_i):.1f} mm/h a las {t}){agree(n)}")
        if winds_i and max(winds_i) >= cfg.wind_threshold_kmh:
            n = sum(1 for v in winds_i if v >= cfg.wind_threshold_kmh)
            # El viento exige acuerdo entre modelos (un solo modelo rozando el umbral es
            # ruido). Se limita al nº de modelos con datos en esa hora: si solo uno
            # responde, no se silencia el aviso por no poder alcanzar el mínimo.
            if n >= min(cfg.min_models_agree_wind, len(winds_i)):
                alerts.append(f"💨 {name}: viento fuerte previsto ({max(winds_i):.0f} km/h a las {t}){agree(n)}")

    accums = [_rolling_accumulated_max(r, _ACCUM_WINDOW_HOURS) for r, _ in series.values()]
    if max(accums) >= cfg.accum_threshold_mm_24h:
        n = sum(1 for a in accums if a >= cfg.accum_threshold_mm_24h)
        riesgo_extra = (
            " ⚠️ Zona de cabecera de cuenca: aunque aquí no llueva mañana, "
            "la riada puede llegar horas después a zonas más bajas y alejadas."
            if is_inland
            else ""
        )
        alerts.append(
            f"🌊 {name}: acumulado extremo previsto en 24h ({max(accums):.0f} mm){agree(n)}.{riesgo_extra}"
        )
    return alerts


@dataclass(frozen=True)
class AemetAviso:
    """Un aviso individual, ya normalizado, venga de RSS o de la API.

    `identity` NO incluye el nivel — identifica "esta situación concreta"
    (provincia/zona + fenómeno) para poder detectar cambios de severidad
    sobre el mismo aviso en vez de tratarlo como uno nuevo cada vez.
    """

    identity: str
    level: str
    phenomenon: str
    zone: str
    raw_text: str


_ALL_SCOPES = "*"


@dataclass(frozen=True)
class FetchResult:
    """Resultado de consultar una fuente de avisos.

    Distingue "la fuente respondió y no hay avisos" (failed_scopes vacío) de
    "la fuente NO respondió" (failed_scopes no vacío). Es imprescindible: si un
    fallo de red se confundiera con "sin avisos", un aviso rojo todavía activo
    se daría por RESUELTO y se borraría del estado en mitad de la emergencia.
    failed_scopes contiene provincias (RSS) o "*" si falló la fuente entera.
    """

    avisos: List["AemetAviso"]
    failed_scopes: frozenset = frozenset()

    @property
    def failed(self) -> bool:
        return bool(self.failed_scopes)


def _parse_aviso_title(title: str) -> Optional[Tuple[str, str, str]]:
    """Extrae (nivel, fenómeno, zona) de un título tipo:
    'Aviso. Nivel amarillo. Vientos. Interior norte de Valencia'
    Devuelve None si el título no sigue ese patrón (p.ej. el ítem
    'Estado completo de avisos...', que se descarta aparte).
    """
    match = _TITLE_RE.match(title.strip())
    if not match:
        return None
    level, phenomenon, zone = match.groups()
    return level.lower(), phenomenon.strip(), zone.strip()


# --- Vigencia de los avisos. AEMET deja en sus feeds/API el ÚLTIMO estado elaborado: un aviso cuya ventana ya
# terminó puede seguir listado hasta que AEMET vuelva a elaborar (el 11-12-2026 el naranja acabó a las 23:59 y se
# siguió «recordando» casi 24 h). Si se puede leer la hora de fin, un aviso caducado se ignora (=> RESUELTO).
# Si NO se puede leer (formato raro, sin zona horaria...), el aviso se deja como activo: mejor de más que perderlo.
# Interruptor sin tocar código: variable AEMET_IGNORE_EXPIRED=false.
_RSS_TS = r"(\d{1,2}):(\d{2})\s+(\d{1,2})-(\d{1,2})-(\d{4})\s*(?:[A-Z]{3,4})?\s*\(UTC\s*([+-])(\d{1,2})(?::?(\d{2}))?\)"
_RSS_WINDOW_RE = re.compile(r"\bde\s+" + _RSS_TS + r"\s+a\s+" + _RSS_TS, re.IGNORECASE)


def _rss_window_end(description: str) -> Optional[dt.datetime]:
    """Hora de fin del aviso leída del texto del RSS («… de 17:00 11-12-2026 CET (UTC+1) a 23:59 11-12-2026 CET (UTC+1)»).
    Si hay varias ventanas, la más tardía. None si no se puede leer."""
    ends: List[dt.datetime] = []
    for found in _RSS_WINDOW_RE.finditer(description or ""):
        g = found.groups()[8:16]
        try:
            offset = int(g[6]) * 60 + int(g[7] or 0)
            tz = dt.timezone(dt.timedelta(minutes=-offset if g[5] == "-" else offset))
            ends.append(dt.datetime(int(g[4]), int(g[3]), int(g[2]), int(g[0]), int(g[1]), tzinfo=tz))
        except ValueError:
            continue
    return max(ends) if ends else None


def _parse_cap_time(raw: Optional[str]) -> Optional[dt.datetime]:
    """Fecha/hora ISO 8601 del CAP (<onset>, <expires>); None si falta, no se entiende o no trae zona horaria."""
    raw = (raw or "").strip()
    if not raw:
        return None
    try:
        moment = dt.datetime.fromisoformat(raw)
    except ValueError:
        return None
    return moment if moment.tzinfo else None


def _is_expired(end: dt.datetime, margin_minutes: float = 0.0) -> bool:
    if os.environ.get("AEMET_IGNORE_EXPIRED", "true").strip().lower() in ("0", "false", "no", "off"):
        return False
    return dt.datetime.now(dt.timezone.utc) >= end + dt.timedelta(minutes=margin_minutes)


def _window_text(onset: Optional[dt.datetime], expires: Optional[dt.datetime]) -> str:
    if expires is None:
        return ""
    start = f"de {_format_local(onset)} " if onset is not None else ""
    return f". Vigente {start}hasta {_format_local(expires)}"


def _phenomenon_label(phenomenon: str) -> str:
    """La API ya llama al fenómeno «Aviso de vientos…»: evita el «el aviso de Aviso de vientos» del RESUELTO."""
    return phenomenon[len("aviso de "):] if phenomenon.lower().startswith("aviso de ") else phenomenon


def check_aemet_avisos_rss() -> FetchResult:
    """Vía (a): todos los avisos activos por provincia vía RSS, sin filtrar por severidad.

    Sin API key: son feeds públicos. El filtrado por `min_severity` se hace
    más tarde, en el ciclo de vida — aquí se devuelve todo para poder
    detectar también bajadas de nivel y resoluciones. Las provincias cuyo feed
    falle se devuelven en `failed_scopes` (no se confunden con "sin avisos").
    """
    avisos: List[AemetAviso] = []
    failed: set = set()

    for province, url in _AEMET_RSS_FEEDS.items():
        try:
            response = requests.get(url, timeout=15)
            response.raise_for_status()
            root = ET.fromstring(response.content)
        except (requests.RequestException, ET.ParseError) as exc:
            logger.warning("No se pudo consultar/parsear el RSS de AEMET para %s: %s", province, exc)
            failed.add(province)
            continue

        for item in root.findall(".//item"):
            title = item.findtext("title") or ""
            description = item.findtext("description") or ""
            parsed = _parse_aviso_title(title)
            if parsed is None:
                continue  # p.ej. el ítem "Estado completo de avisos...", no es un aviso individual
            level, phenomenon, zone = parsed
            window_end = _rss_window_end(description)
            if window_end is not None and _is_expired(window_end, 1.0):
                logger.info(
                    "AEMET RSS: aviso caducado ignorado (%s — %s, nivel %s, terminó %s)",
                    province, zone, level, _format_local(window_end),
                )
                continue
            identity = f"{province}::{phenomenon}::{zone}"
            avisos.append(
                AemetAviso(
                    identity=identity,
                    level=level,
                    phenomenon=phenomenon,
                    zone=f"{province} — {zone}",
                    raw_text=html.escape(
                        f"AEMET {province} — Nivel {level.upper()}: {phenomenon} en {zone}. {description}".strip(), quote=False
                    ),
                )
            )
    return FetchResult(avisos=avisos, failed_scopes=frozenset(failed))


_AEMET_KEY_WARN_DAYS = (14, 7, 3, 1)  # avisos cuando quedan <= N días; además uno al caducar
_API_KEY_RE = re.compile(r"(api_key=)[^&\s'\"]+", re.IGNORECASE)


def _redact(text: object) -> str:
    """Quita la clave de API de cualquier texto (las excepciones de requests incluyen la URL
    completa, con ?api_key=..., y acabarían en el log/journal)."""
    return _API_KEY_RE.sub(r"\1***", str(text))


def aemet_key_expiry(api_key: str) -> Optional[dt.datetime]:
    """Fecha de caducidad (UTC) de la clave de AEMET OpenData, leída de su propio contenido.

    La clave es un JWT; su campo `exp` dice cuándo caduca (3 meses tras generarla). Solo se
    DECODIFICA (no se verifica firma: no hace falta ni se puede). Devuelve None si la clave no
    tiene ese formato, y en ese caso simplemente no hay avisos de caducidad.
    """
    try:
        payload = api_key.split(".")[1]
        payload += "=" * (-len(payload) % 4)
        exp = json.loads(base64.urlsafe_b64decode(payload))["exp"]
        return dt.datetime.fromtimestamp(float(exp), tz=dt.timezone.utc)
    except (IndexError, ValueError, KeyError, TypeError, json.JSONDecodeError):
        return None


def aemet_key_stage(expiry: dt.datetime, now: dt.datetime) -> int:
    """0 = sin aviso; 1..4 = cruzados los umbrales de 14/7/3/1 días; 5 = caducada."""
    if now >= expiry:
        return len(_AEMET_KEY_WARN_DAYS) + 1
    days_left = (expiry - now).total_seconds() / 86400.0
    return sum(1 for t in _AEMET_KEY_WARN_DAYS if days_left <= t)


def aemet_key_message(expiry: dt.datetime, now: dt.datetime, stage: int) -> str:
    when = _format_local(expiry)
    if stage > len(_AEMET_KEY_WARN_DAYS):
        return (
            f"🔑 La clave de AEMET OpenData CADUCÓ el {when}. La vía API ya no funciona; los avisos de AEMET "
            f"siguen llegando por RSS (no usa clave). Genera una nueva en "
            f"https://opendata.aemet.es/centrodedescargas/altaUsuario (solo pide tu email; la clave llega por correo) y pégala en el secret AEMET_API_KEY de GitHub: https://github.com/iverolibros-project/weather-alert-actions/settings/secrets/actions"
        )
    days = max(0, int((expiry - now).total_seconds() // 86400))
    return (
        f"🔑 La clave de AEMET OpenData caduca en {days} día(s) (el {when}). Solicita una nueva en "
        f"https://opendata.aemet.es/centrodedescargas/altaUsuario (solo pide tu email; la clave llega por correo) y pégala en el secret AEMET_API_KEY de GitHub: https://github.com/iverolibros-project/weather-alert-actions/settings/secrets/actions "
        f"antes de esa fecha. Hasta entonces todo sigue funcionando."
    )


def _aemet_get(url: str, **kwargs):
    """requests.get con UN reintento si AEMET responde 429 (límite de peticiones por clave).

    Espera lo que diga Retry-After (acotado a 1-15 s) o 5 s. Si el segundo intento también falla,
    el llamador recibe la respuesta tal cual y su raise_for_status() la trata como fallo de la fuente."""
    response = requests.get(url, **kwargs)
    if getattr(response, "status_code", None) == 429:
        try:
            wait = float(response.headers.get("Retry-After", ""))
        except (ValueError, AttributeError, TypeError):
            wait = 5.0
        wait = max(1.0, min(wait, 15.0))
        logger.info("AEMET respondió 429 (demasiadas peticiones); reintento una vez en %.0f s", wait)
        time.sleep(wait)
        response = requests.get(url, **kwargs)
    return response


def _is_due(last_raw: Optional[str], now: dt.datetime, interval_minutes: float) -> bool:
    """¿Toca consultar? Hay un margen del 15 % para que el jitter de los relojes (7 min / 10,0 min / 9,9 min...)
    no retrase una consulta a la ejecución siguiente. Sin marca previa (o ilegible) => toca."""
    if not last_raw:
        return True
    try:
        elapsed = (now - dt.datetime.fromisoformat(last_raw)).total_seconds() / 60.0
    except ValueError:
        return True
    return elapsed >= interval_minutes * 0.85


def check_aemet_avisos_api(api_key: str) -> FetchResult:
    """Vía (b): todos los avisos activos vía la API oficial avisos_cap, sin filtrar por severidad.

    Dos pasos: esta llamada da un JSON con una URL en 'datos' que apunta a
    un .tar.gz con los avisos en CAP/XML. El <severity> CAP se traduce a
    color con la tabla oficial de AEMET (ver _CAP_SEVERITY_TO_COLOR).
    """
    try:
        meta_response = _aemet_get(_AEMET_API_URL, params={"api_key": api_key}, timeout=15)
        meta_response.raise_for_status()
        meta = meta_response.json()
        data_url = meta.get("datos")
        if not data_url:
            logger.warning("AEMET (vía API) no devolvió una URL de datos: %s", _redact(meta))
            return FetchResult(avisos=[], failed_scopes=frozenset({_ALL_SCOPES}))

        data_response = _aemet_get(data_url, timeout=30)
        data_response.raise_for_status()

        avisos: List[AemetAviso] = []
        ns = {"cap": "urn:oasis:names:tc:emergency:cap:1.2"}
        with tarfile.open(fileobj=BytesIO(data_response.content)) as tar:
            for member in tar.getmembers():
                if not member.name.endswith(".xml"):
                    continue
                fileobj = tar.extractfile(member)
                if fileobj is None:
                    continue
                root = ET.fromstring(fileobj.read())
                infos = root.findall("cap:info", ns)
                # AEMET publica cada aviso dos veces en el mismo CAP: <info> en español y <info> en inglés
                # (otro texto de <event>, así que se contaba como un aviso distinto y llegaba duplicado).
                # Nos quedamos con el español; si un fichero no trajera ninguno, con todos (mejor duplicar que perder).
                infos_es = [
                    i for i in infos
                    if (i.findtext("cap:language", default="", namespaces=ns) or "").strip().lower().startswith("es")
                ]
                for info in (infos_es or infos):
                    cap_severity = (info.findtext("cap:severity", default="", namespaces=ns) or "").lower()
                    event = info.findtext("cap:event", default="", namespaces=ns) or ""
                    area_desc = info.findtext("cap:area/cap:areaDesc", default="", namespaces=ns) or ""

                    if area_desc and not any(p in area_desc.lower() for p in _AEMET_PROVINCE_NAMES_VALENCIANA):
                        continue

                    color = _CAP_SEVERITY_TO_COLOR.get(cap_severity)
                    if color is None:
                        continue

                    onset = _parse_cap_time(info.findtext("cap:onset", default="", namespaces=ns))
                    expires = _parse_cap_time(info.findtext("cap:expires", default="", namespaces=ns))
                    if expires is not None and _is_expired(expires):
                        logger.info(
                            "AEMET API: aviso caducado ignorado (%s — %s, nivel %s, terminó %s)",
                            area_desc, event, color, _format_local(expires),
                        )
                        continue

                    identity = f"{area_desc}::{event}"
                    avisos.append(
                        AemetAviso(
                            identity=identity,
                            level=color,
                            phenomenon=event,
                            zone=area_desc,
                            raw_text=html.escape(
                                f"AEMET {area_desc} — Nivel {color.upper()}: {event}{_window_text(onset, expires)}", quote=False
                            ),
                        )
                    )
        return FetchResult(avisos=avisos)
    except (requests.RequestException, tarfile.TarError, ET.ParseError, ValueError) as exc:
        logger.warning("No se pudo consultar/parsear la API avisos_cap de AEMET: %s", _redact(exc))
        return FetchResult(avisos=[], failed_scopes=frozenset({_ALL_SCOPES}))


def _process_aemet_source(
    avisos: List[AemetAviso],
    old_tracked: Dict[str, dict],
    min_severity: str,
    repeat_interval_hours: float,
    now: dt.datetime,
    failed_scopes: frozenset = frozenset(),
) -> Tuple[List[str], Dict[str, dict]]:
    """Aplica el ciclo de vida NUEVO / ACTUALIZACIÓN / SIGUE ACTIVO / RESUELTO
    a los avisos de UNA fuente (RSS o API), comparando contra su estado anterior.

    `failed_scopes`: provincias (o "*" = todo) que NO se pudieron consultar en esta
    ejecución. Los avisos ya seguidos en esos ámbitos se conservan tal cual: sin
    respuesta no se puede afirmar que sigan activos ni que hayan terminado, así que
    ni se recuerdan ni se dan por RESUELTOS (evita un "resuelto" falso por un
    simple corte de red durante una alerta roja).

    Devuelve (líneas_a_notificar, nuevo_estado_de_esta_fuente).
    """
    def _is_unreachable(identity: str) -> bool:
        return _ALL_SCOPES in failed_scopes or identity.split("::", 1)[0] in failed_scopes

    min_rank = _SEVERITY_ORDER.get(min_severity.lower(), _SEVERITY_ORDER["naranja"])
    # Un mismo fenómeno+zona puede venir varias veces en la misma fuente con niveles distintos (p. ej. el RSS
    # lista el naranja de hoy y un amarillo de otro día con idéntica identidad). Antes ganaba el ÚLTIMO de la
    # lista, así que un amarillo posterior podía tapar al naranja y no se avisaba nunca. Ahora gana el MÁS GRAVE.
    current_by_identity: Dict[str, AemetAviso] = {}
    for a in avisos:
        cur = current_by_identity.get(a.identity)
        if cur is None or _SEVERITY_ORDER.get(a.level, 0) > _SEVERITY_ORDER.get(cur.level, 0):
            current_by_identity[a.identity] = a
    new_tracked: Dict[str, dict] = {}
    messages: List[str] = []

    for identity, aviso in current_by_identity.items():
        rank = _SEVERITY_ORDER.get(aviso.level, 0)
        prev = old_tracked.get(identity)

        if prev is None:
            if rank >= min_rank:
                messages.append(f"🆕 NUEVO — {aviso.raw_text}")
                new_tracked[identity] = {
                    "level": aviso.level,
                    "last_notified": now.isoformat(),
                    "zone": aviso.zone,
                    "phenomenon": aviso.phenomenon,
                }
            # Por debajo del umbral y nunca visto antes: no se notifica ni se trackea.
            continue

        if aviso.level != prev["level"]:
            messages.append(
                f"🔄 ACTUALIZACIÓN — {aviso.zone}: pasó de {prev['level'].upper()} a "
                f"{aviso.level.upper()}. {aviso.raw_text}"
            )
            new_tracked[identity] = {
                "level": aviso.level,
                "last_notified": now.isoformat(),
                "zone": aviso.zone,
                "phenomenon": aviso.phenomenon,
            }
            continue

        last_notified = dt.datetime.fromisoformat(prev["last_notified"])
        if (now - last_notified).total_seconds() >= repeat_interval_hours * 3600:
            messages.append(f"🔁 SIGUE ACTIVO — {aviso.raw_text}")
            new_tracked[identity] = {**prev, "last_notified": now.isoformat()}
        else:
            new_tracked[identity] = prev  # sin cambios y sin que toque recordar todavía

    for identity, prev in old_tracked.items():
        if identity not in current_by_identity:
            if _is_unreachable(identity):
                new_tracked[identity] = prev  # no se puede confirmar: se conserva
                continue
            messages.append(
                f"✅ RESUELTO — {prev.get('zone', identity)}: el aviso de {_phenomenon_label(prev.get('phenomenon', ''))} "
                f"(nivel {prev['level'].upper()}) ha finalizado."
            )
            # No se añade a new_tracked: se elimina del estado.

    return messages, new_tracked


_SAIH_LLUVIA_URL = "https://saih.chj.es/mapa-lluvias"
_SAIH_MARKER = "let estaciones ="


@dataclass(frozen=True)
class SaihEstacion:
    id: str
    nombre: str
    poblacion: str
    provincia: str
    lluvia_1h: Optional[float]
    lluvia_4h: Optional[float]
    lluvia_12h: Optional[float]
    lluvia_24h: Optional[float]
    fecha: Optional[dt.datetime]  # hora (UTC) de la última medición de 1 h


def _parse_saih_fecha(raw: Optional[str]) -> Optional[dt.datetime]:
    if not raw:
        return None
    try:
        return dt.datetime.fromisoformat(raw.replace("Z", "+00:00"))
    except ValueError:
        return None


def _extract_saih_json(page_html: str, marker: str, what: str) -> list:
    """Lee el array JSON que las páginas del SAIH incrustan como `let <nombre> = [...]`.

    Lanza ValueError si falta, está roto o vacío (cambio de diseño, página de error o de
    cortafuegos...): nunca devuelve una lista vacía que se confundiría con "sin alertas".
    """
    idx = page_html.find(marker)
    if idx < 0:
        raise ValueError(f"no se encontró el listado de {what} en la página (¿cambió el diseño o es una página de error?)")
    start = page_html.find("[", idx)
    if start < 0:
        raise ValueError(f"listado de {what} sin corchete de apertura")
    try:
        raw, _ = json.JSONDecoder().raw_decode(page_html, start)
    except json.JSONDecodeError as exc:
        raise ValueError(f"listado de {what} no es JSON válido: {exc}") from exc
    if not isinstance(raw, list) or not raw:
        raise ValueError(f"listado de {what} vacío")
    return raw


def _num(v) -> Optional[float]:
    return float(v) if isinstance(v, (int, float)) and not isinstance(v, bool) else None


def parse_saih_lluvia(page_html: str) -> List[SaihEstacion]:
    """Extrae las estaciones del JSON incrustado en el HTML de saih.chj.es/mapa-lluvias.

    La página trae `let estaciones = [ {...}, ... ];` dentro de un <script>, con la lluvia
    medida (1/4/12/24 h) de cada pluviómetro. Verificado el 2026-11-18 con la página
    real: 184 estaciones, algunas con valores null (se toleran). Lanza ValueError si la
    estructura no es la esperada (cambio de diseño, página de error/cortafuegos...).
    """
    raw = _extract_saih_json(page_html, _SAIH_MARKER, "estaciones")

    num = _num
    estaciones: List[SaihEstacion] = []
    for d in raw:
        if not isinstance(d, dict) or d.get("fldTEstado") is False:
            continue
        estaciones.append(
            SaihEstacion(
                id=str(d.get("idEstacionRemota", "")),
                nombre=str(d.get("fldTNombre", "?")),
                poblacion=str(d.get("fldTPoblacion", "") or ""),
                provincia=str(d.get("fldTProvincia", "") or ""),
                lluvia_1h=num(d.get("lluvia_1h")),
                lluvia_4h=num(d.get("lluvia_4h")),
                lluvia_12h=num(d.get("lluvia_12h")),
                lluvia_24h=num(d.get("lluvia_24h")),
                fecha=_parse_saih_fecha(d.get("fecha_1h")),
            )
        )
    if not estaciones:
        raise ValueError("ninguna estación activa en el listado")
    return estaciones


def fetch_saih_lluvia(user_agent: str) -> List[SaihEstacion]:
    response = requests.get(_SAIH_LLUVIA_URL, headers={"User-Agent": user_agent}, timeout=20)
    response.raise_for_status()
    return parse_saih_lluvia(response.text)


def saih_freshness_problem(estaciones: List[SaihEstacion], now: dt.datetime, max_minutes: float) -> Optional[str]:
    """Si el dato más reciente es demasiado viejo, la fuente responde pero NO está al día."""
    fechas = [e.fecha for e in estaciones if e.fecha is not None]
    if not fechas:
        return "ninguna estación trae fecha de medición"
    age = (now - max(fechas)).total_seconds() / 60.0
    if age > max_minutes:
        return f"el dato más reciente tiene {int(age)} min de antigüedad (máximo tolerado: {int(max_minutes)})"
    return None


def find_saih_alerts(estaciones: List[SaihEstacion], cfg: Config) -> Dict[str, Tuple[str, str, float]]:
    """{id_estación: (firma, línea, intensidad)} para las estaciones sobre algún umbral medido."""
    out: Dict[str, Tuple[str, str, float]] = {}
    for e in estaciones:
        hits: List[Tuple[str, float]] = []
        if e.lluvia_1h is not None and e.lluvia_1h >= cfg.saih_rain_1h_mm:
            hits.append(("1 h", e.lluvia_1h))
        if e.lluvia_12h is not None and e.lluvia_12h >= cfg.saih_rain_12h_mm:
            hits.append(("12 h", e.lluvia_12h))
        if e.lluvia_24h is not None and e.lluvia_24h >= cfg.saih_rain_24h_mm:
            hits.append(("24 h", e.lluvia_24h))
        if not hits:
            continue
        # La firma solo recoge QUÉ ventanas superan umbral (no los mm exactos, que cambian
        # en cada lectura): así no se repite el aviso por cada décima de lluvia más.
        signature = "|".join(w for w, _ in hits)
        where = ", ".join(x for x in (e.poblacion, e.provincia) if x)
        measured = ", ".join(f"{v:.0f} mm en {w}" for w, v in hits)
        when = f", medido {_format_local(e.fecha)}" if e.fecha else ""
        line = f"🌧️ {html.escape(e.nombre)} ({html.escape(where)}): {measured}{when}"
        out[e.id] = (signature, line, max(v for _, v in hits))
    return out


# --- AEMET observaciones: lluvia MEDIDA en estaciones meteorológicas (API OpenData, misma
# clave que los avisos). Complementa al SAIH (desactivado): lo que ya ha caído, no una
# previsión. Endpoint convencional/todas: ~24 h de datos horarios por estación; `prec` = mm
# acumulados en la hora que termina en `fint` (UTC según la documentación de AEMET; el log
# de cada ejecución muestra la edad del dato para poder comprobarlo). ---
_AEMET_OBS_URL = "https://opendata.aemet.es/opendata/api/observacion/convencional/todas"


@dataclass(frozen=True)
class AemetObsEstacion:
    id: str
    nombre: str
    lat: float
    lon: float
    lluvia_1h: Optional[float]
    lluvia_4h: Optional[float]
    lluvia_12h: Optional[float]  # cota MÍNIMA: suma de las horas disponibles (AEMET da solo ~7-13 h de histórico)
    fecha: dt.datetime  # `fint` de la última lectura (UTC)
    subhoraria: bool = False  # la estación manda más de una lectura por hora (no se suman: se usa la última de cada hora)
    horas: int = 0  # nº de horas distintas con lectura (diagnóstico de huecos / profundidad del histórico)


def _parse_aemet_fint(raw: object) -> Optional[dt.datetime]:
    if not isinstance(raw, str) or not raw:
        return None
    try:
        moment = dt.datetime.fromisoformat(raw.replace("Z", "+00:00"))
    except ValueError:
        return None
    return moment if moment.tzinfo else moment.replace(tzinfo=dt.timezone.utc)


def _window_sum(by_hour: Dict[dt.datetime, Optional[float]], newest_hour: dt.datetime, hours: int) -> Optional[float]:
    """Suma de los mm de las `hours` horas que terminan en `newest_hour`, con las horas que haya.

    Es una cota MÍNIMA de lo llovido (la lluvia no es negativa, así que faltar horas solo puede
    quedarse corto, nunca inventar lluvia): sirve para alertar sin falsos positivos. None si no
    hay ninguna hora con dato."""
    present = [v for v in (by_hour.get(newest_hour - dt.timedelta(hours=i)) for i in range(hours)) if v is not None]
    return float(sum(present)) if present else None


def parse_aemet_observaciones(records: object) -> List[AemetObsEstacion]:
    """Agrupa las lecturas de `observacion/convencional/todas` por estación y calcula la lluvia
    de 1/4/12/24 h. Lanza ValueError si la estructura no es la esperada o no hay ninguna
    estación con coordenadas y fecha (nunca devuelve una lista vacía que parecería "sin lluvia")."""
    if not isinstance(records, list) or not records:
        raise ValueError("el listado de observaciones no es una lista o está vacío")
    grouped: Dict[str, List[dict]] = {}
    for r in records:
        if isinstance(r, dict) and r.get("idema"):
            grouped.setdefault(str(r["idema"]), []).append(r)

    out: List[AemetObsEstacion] = []
    for idema, rows in grouped.items():
        lat, lon, nombre = None, None, ""
        by_hour: Dict[dt.datetime, Tuple[dt.datetime, Optional[float]]] = {}  # hora -> (fint, prec) de la última lectura
        subhoraria = False
        for r in rows:
            fint = _parse_aemet_fint(r.get("fint"))
            if fint is None:
                continue
            lat = _num(r.get("lat")) if lat is None else lat
            lon = _num(r.get("lon")) if lon is None else lon
            nombre = nombre or str(r.get("ubi") or "")
            prec = _num(r.get("prec"))
            if prec is not None and prec < 0:  # códigos de "dato no válido"
                prec = None
            hour = fint.replace(minute=0, second=0, microsecond=0)
            if fint.minute or fint.second:
                hour = hour + dt.timedelta(hours=1)  # lectura a y 20, 40...: cuenta para la hora que termina
            prev = by_hour.get(hour)
            if prev is not None and prev[0] != fint:
                subhoraria = True
            if prev is None or fint >= prev[0]:
                by_hour[hour] = (fint, prec)
        if lat is None or lon is None or not by_hour:
            continue
        hourly = {h: p for h, (_, p) in by_hour.items()}
        newest_hour = max(hourly)
        out.append(
            AemetObsEstacion(
                id=idema,
                nombre=nombre or idema,
                lat=lat,
                lon=lon,
                lluvia_1h=hourly[newest_hour],
                lluvia_4h=_window_sum(hourly, newest_hour, 4),
                lluvia_12h=_window_sum(hourly, newest_hour, 12),
                fecha=by_hour[newest_hour][0],
                subhoraria=subhoraria,
                horas=len(hourly),
            )
        )
    if not out:
        raise ValueError("ninguna estación con coordenadas y fecha en el listado de observaciones")
    return out


def fetch_aemet_observaciones(api_key: str) -> List[AemetObsEstacion]:
    """Dos pasos, como el resto de la API de AEMET: un JSON con la URL de los datos y luego los datos."""
    meta_response = _aemet_get(_AEMET_OBS_URL, params={"api_key": api_key}, timeout=20)
    meta_response.raise_for_status()
    meta = meta_response.json()
    data_url = meta.get("datos") if isinstance(meta, dict) else None
    if not data_url:
        detail = meta.get("descripcion") if isinstance(meta, dict) else None
        raise ValueError(f"AEMET no devolvió la URL de datos de observaciones ({_redact(detail or meta)})")
    data_response = _aemet_get(data_url, timeout=60)
    data_response.raise_for_status()
    raw = data_response.content
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        text = raw.decode("latin-1")  # AEMET a veces sirve ISO-8859-1
    try:
        records = json.loads(text)
    except json.JSONDecodeError as exc:
        raise ValueError(f"observaciones de AEMET no son JSON válido: {exc}") from exc
    return parse_aemet_observaciones(records)


def _haversine_km(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    from math import asin, cos, radians, sin, sqrt

    dlat, dlon = radians(lat2 - lat1), radians(lon2 - lon1)
    a = sin(dlat / 2) ** 2 + cos(radians(lat1)) * cos(radians(lat2)) * sin(dlon / 2) ** 2
    return 2 * 6371.0 * asin(sqrt(a))


def select_obs_near_points(
    estaciones: List[AemetObsEstacion], points: List[Tuple[str, float, float]], radius_km: float
) -> List[Tuple[AemetObsEstacion, float, str]]:
    """Estaciones a <= radius_km de algún punto vigilado: [(estación, km, nombre corto del punto más cercano)]."""
    near: List[Tuple[AemetObsEstacion, float, str]] = []
    for e in estaciones:
        best: Optional[Tuple[float, str]] = None
        for name, plat, plon in points:
            d = _haversine_km(e.lat, e.lon, plat, plon)
            if best is None or d < best[0]:
                best = (d, name.split(" (")[0])
        if best is not None and best[0] <= radius_km:
            near.append((e, best[0], best[1]))
    return near


def aemet_obs_freshness_problem(
    estaciones: List[AemetObsEstacion], now: dt.datetime, max_minutes: float
) -> Optional[str]:
    """Responde pero no está al día (o las fechas no cuadran con la hora UTC supuesta)."""
    if not estaciones:
        return "ninguna estación cercana a los puntos vigilados"
    newest = max(e.fecha for e in estaciones)
    age = (now - newest).total_seconds() / 60.0
    if age < -15:
        return f"las fechas de las lecturas están {int(-age)} min en el futuro (¿zona horaria distinta de UTC?)"
    if age > max_minutes:
        return f"el dato más reciente tiene {int(age)} min de antigüedad (máximo tolerado: {int(max_minutes)})"
    return None


def find_aemet_obs_alerts(
    near: List[Tuple[AemetObsEstacion, float, str]], cfg: Config
) -> Dict[str, Tuple[str, str, float]]:
    """{id_estación: (firma, línea, intensidad)} para las estaciones sobre algún umbral medido."""
    out: Dict[str, Tuple[str, str, float]] = {}
    for e, km, point in near:
        hits: List[Tuple[str, float]] = []
        if e.lluvia_1h is not None and e.lluvia_1h >= cfg.aemet_obs_rain_1h_mm:
            hits.append(("1 h", e.lluvia_1h))
        if e.lluvia_12h is not None and e.lluvia_12h >= cfg.aemet_obs_rain_12h_mm:
            hits.append(("12 h", e.lluvia_12h))
        if not hits:
            continue
        signature = "|".join(w for w, _ in hits)  # solo QUÉ ventanas superan umbral, no los mm exactos
        measured = ", ".join(
            f"{'al menos ' if w == '12 h' and e.horas < 10 else ''}{v:.0f} mm en {w}" for w, v in hits
        )
        line = (
            f"🌧️ {html.escape(e.nombre)} (a {km:.0f} km de {html.escape(point)}): {measured}, "
            f"medido {_format_local(e.fecha)}"
        )
        out[e.id] = (signature, line, max(v for _, v in hits))
    return out


_SAIH_CAUDALES_URL = "https://saih.chj.es/mapa-aforos"
_SAIH_CAUDALES_MARKER = "let aforos ="
# Si una estación en alerta baja de este % del umbral mínimo, se considera pasada: evita
# avisos repetidos cuando el caudal oscila justo alrededor del umbral.
_CAUDAL_HYSTERESIS = 0.9


@dataclass(frozen=True)
class SaihAforo:
    id: str  # idVariable (una estación puede tener varias variables)
    nombre: str
    variable: str
    tipo: str  # "Af" = estación de aforo en río, "Em" = salida de embalse
    poblacion: str
    provincia: str
    umbrales: Tuple[float, float, float]  # bajo, medio, alto (m³/s), definidos por la CHJ
    caudal: Optional[float]  # m³/s
    fecha: Optional[dt.datetime]
    estado: int  # indicador de calidad del dato (0 = normal; 128/130 observados, sin documentar)


def parse_saih_aforos(page_html: str) -> List[SaihAforo]:
    """Extrae los caudales del JSON incrustado en saih.chj.es/mapa-aforos (`let aforos = [...]`).

    Verificado el 2026-11-18 con la página real: 80 variables (65 aforos en río y 15 salidas
    de embalse), cada una con sus tres umbrales oficiales. Las que no traen tres umbrales
    válidos y crecientes se descartan (sin umbral no hay nada con qué comparar).
    """
    raw = _extract_saih_json(page_html, _SAIH_CAUDALES_MARKER, "aforos")
    aforos: List[SaihAforo] = []
    for d in raw:
        if not isinstance(d, dict) or d.get("fldTEstado") is False:
            continue
        th = tuple(_num(d.get(k)) for k in ("fldFUmbralBajo", "fldFUmbralMedio", "fldFUmbralAlto"))
        if None in th or not (0 < th[0] < th[1] < th[2]):
            continue
        estado = d.get("lastValueEstado")
        aforos.append(
            SaihAforo(
                id=str(d.get("idVariable", "")),
                nombre=str(d.get("fldTNombre", "?")),
                variable=str(d.get("fldTNombreVariable", "") or ""),
                tipo=str(d.get("fldTTipo", "") or ""),
                poblacion=str(d.get("fldTPoblacion", "") or ""),
                provincia=str(d.get("fldTProvincia", "") or ""),
                umbrales=th,  # type: ignore[arg-type]
                caudal=_num(d.get("fldNUltimoValor")),
                fecha=_parse_saih_fecha(d.get("fldDFechaComunicacion")),
                estado=int(estado) if isinstance(estado, (int, float)) and not isinstance(estado, bool) else 0,
            )
        )
    if not aforos:
        raise ValueError("ningún aforo activo con umbrales válidos en el listado")
    return aforos


def fetch_saih_aforos(user_agent: str) -> List[SaihAforo]:
    response = requests.get(_SAIH_CAUDALES_URL, headers={"User-Agent": user_agent}, timeout=20)
    response.raise_for_status()
    return parse_saih_aforos(response.text)


def saih_aforos_freshness_problem(aforos: List[SaihAforo], now: dt.datetime, max_minutes: float) -> Optional[str]:
    fechas = [a.fecha for a in aforos if a.fecha is not None]
    if not fechas:
        return "ningún aforo trae fecha de medición"
    age = (now - max(fechas)).total_seconds() / 60.0
    if age > max_minutes:
        return f"el dato más reciente tiene {int(age)} min de antigüedad (máximo tolerado: {int(max_minutes)})"
    return None


def caudal_level(aforo: SaihAforo) -> int:
    """0 = bajo los umbrales; 1/2/3 = supera el umbral bajo/medio/alto."""
    if aforo.caudal is None:
        return 0
    return sum(1 for t in aforo.umbrales if aforo.caudal >= t)


def find_saih_caudal_alerts(
    aforos: List[SaihAforo], cfg: Config, now: dt.datetime, previous: Dict[str, int]
) -> Dict[str, Tuple[int, str, float, bool]]:
    """{id: (nivel_activo, línea, ratio_sobre_umbral_bajo, es_nuevo_o_escalada)} para los caudales en alerta.

    - Solo se avisa al SUBIR de nivel (o al aparecer): bajar de alto a medio no re-avisa y
      volver a subir tampoco, mientras el caudal siga en alerta. Se conserva el nivel
      máximo alcanzado hasta que el caudal baje claramente (histéresis) del umbral mínimo.
    - Estaciones con su propia lectura muy antigua se ignoran: un valor alto de un sensor
      muerto no es una situación actual.
    """
    min_level = _CAUDAL_LEVELS.index(cfg.saih_caudal_min_level) + 1
    stale_limit = cfg.saih_max_staleness_minutes * 3
    out: Dict[str, Tuple[int, str, float, bool]] = {}
    for a in aforos:
        if a.caudal is None or a.fecha is None or (now - a.fecha).total_seconds() / 60.0 > stale_limit:
            continue
        level = caudal_level(a)
        old = previous.get(a.id, 0)
        if level >= min_level:
            active = max(level, old)
        elif old and a.caudal >= _CAUDAL_HYSTERESIS * a.umbrales[min_level - 1]:
            active = old  # sigue "en alerta" pero sin re-avisar
        else:
            continue
        is_new = level >= min_level and level > old
        where = ", ".join(x for x in (a.poblacion, a.provincia) if x)
        kind = "salida de embalse" if a.tipo == "Em" else "río"
        nivel_txt = _CAUDAL_LEVELS[level - 1].upper() if level else "por debajo del mínimo"
        flag = f" ⚠️ dato con indicador de calidad {a.estado}" if a.estado else ""
        line = (
            f"🌊 {html.escape(a.nombre)} — {html.escape(a.variable)} ({html.escape(where)}, {kind}): "
            f"{a.caudal:.1f} m³/s, nivel {nivel_txt} "
            f"(umbrales {a.umbrales[0]:g}/{a.umbrales[1]:g}/{a.umbrales[2]:g}), medido {_format_local(a.fecha)}{flag}"
        )
        out[a.id] = (active, line, a.caudal / a.umbrales[0], is_new)
    return out


_SAIH_EMBALSES_URL = "https://saih.chj.es/mapa-embalses"
_SAIH_EMBALSES_MARKER = "let embalses ="
# Si el nivel (cota) del embalse está a más de estos metros del nivel de vertido, un
# "llenado ≥ 90 %" es incoherente (volumen y cota se contradicen): se descarta y se
# cuenta en el resumen, en vez de avisar con un dato que ya sabemos que no cuadra.
_EMBALSE_MAX_GAP_TO_SPILL_M = 10.0
_FILL_HYSTERESIS_POINTS = 3.0


@dataclass(frozen=True)
class SaihEmbalse:
    id: str
    nombre: str
    poblacion: str
    provincia: str
    volumen_hm3: Optional[float]
    volumen_nmn_hm3: Optional[float]  # volumen a nivel máximo normal
    cota: Optional[float]
    cota_vertido: Optional[float]
    entrada_m3s: Optional[float]
    umbrales_salida: Optional[Tuple[float, float, float]]  # de la salida a río (la CHJ los usa también para vigilar)
    fecha: Optional[dt.datetime]
    estado_volumen: int

    @property
    def llenado_pct(self) -> Optional[float]:
        if self.volumen_hm3 is None or not self.volumen_nmn_hm3 or self.volumen_nmn_hm3 <= 0:
            return None
        return 100.0 * self.volumen_hm3 / self.volumen_nmn_hm3

    @property
    def distancia_vertido_m(self) -> Optional[float]:
        if self.cota is None or self.cota_vertido is None:
            return None
        return self.cota_vertido - self.cota


def parse_saih_embalses(page_html: str) -> List[SaihEmbalse]:
    """Extrae los embalses del JSON de saih.chj.es/mapa-embalses (`let embalses = [...]`).

    Verificado el 2026-11-18 con la página real: 25 embalses. Ojo: el volumen y la cota no
    siempre cuadran entre sí (p. ej. Escalona: 104 % de llenado con la cota 39 m por debajo
    del vertido), por eso las alertas de llenado se validan contra la cota.
    """
    raw = _extract_saih_json(page_html, _SAIH_EMBALSES_MARKER, "embalses")
    out: List[SaihEmbalse] = []
    for d in raw:
        if not isinstance(d, dict) or d.get("fldTEstado") is False:
            continue
        th = tuple(_num(d.get(k)) for k in ("umbralBajoCaudalSalidaRio", "umbralMedioCaudalSalidaRio", "umbralAltoCaudalSalidaRio"))
        valid_th = th if None not in th and 0 < th[0] < th[1] < th[2] else None  # type: ignore[operator]
        estado = d.get("estadoVolumenEmbalse")
        out.append(
            SaihEmbalse(
                id=str(d.get("idEstacionRemota", "")),
                nombre=str(d.get("fldTNombre", "?")),
                poblacion=str(d.get("fldTPoblacion", "") or ""),
                provincia=str(d.get("fldTProvincia", "") or ""),
                volumen_hm3=_num(d.get("valorVolumenEmbalse")),
                volumen_nmn_hm3=_num(d.get("fldFVolumenNMN")),
                cota=_num(d.get("valorCotaEmbalse")),
                cota_vertido=_num(d.get("fldFCotaVertido")),
                entrada_m3s=_num(d.get("valorCaudalRecibido")),
                umbrales_salida=valid_th,  # type: ignore[arg-type]
                fecha=_parse_saih_fecha(d.get("fechaComunicacionVolumenEmbalse")),
                estado_volumen=int(estado) if isinstance(estado, (int, float)) and not isinstance(estado, bool) else 0,
            )
        )
    if not out:
        raise ValueError("ningún embalse activo en el listado")
    return out


def fetch_saih_embalses(user_agent: str) -> List[SaihEmbalse]:
    response = requests.get(_SAIH_EMBALSES_URL, headers={"User-Agent": user_agent}, timeout=20)
    response.raise_for_status()
    return parse_saih_embalses(response.text)


def saih_embalses_freshness_problem(embalses: List[SaihEmbalse], now: dt.datetime, max_minutes: float) -> Optional[str]:
    fechas = [e.fecha for e in embalses if e.fecha is not None]
    if not fechas:
        return "ningún embalse trae fecha de medición"
    age = (now - max(fechas)).total_seconds() / 60.0
    if age > max_minutes:
        return f"el dato más reciente tiene {int(age)} min de antigüedad (máximo tolerado: {int(max_minutes)})"
    return None


def find_saih_embalse_alerts(
    embalses: List[SaihEmbalse], cfg: Config, now: dt.datetime, previous: Dict[str, int]
) -> Tuple[Dict[str, Tuple[int, str, float, bool]], List[str]]:
    """({clave: (nivel_activo, línea, intensidad, es_nuevo_o_escalada)}, [embalses con datos incoherentes]).

    Dos vigilancias por embalse, ambas "solo avisa al escalar" y con histéresis:
      - fill::<id>  llenado >= SAIH_EMBALSE_FILL_PCT (nivel 1) / FILL_CRIT_PCT (nivel 2).
      - in::<id>    caudal de ENTRADA contra los umbrales bajo/medio/alto de la salida a río
                    de ese embalse (solo si la CHJ los define): es la señal medida más
                    temprana de una avenida entrando en el embalse.
    La SALIDA de los embalses ya la cubre la fuente de caudales; no se duplica aquí.
    """
    min_level = _CAUDAL_LEVELS.index(cfg.saih_caudal_min_level) + 1
    stale_limit = cfg.saih_max_staleness_minutes * 3
    out: Dict[str, Tuple[int, str, float, bool]] = {}
    inconsistent: List[str] = []

    def decide(key: str, level: int, minimum: int, still_active: bool) -> Optional[Tuple[int, bool]]:
        old = previous.get(key, 0)
        if level >= minimum:
            return max(level, old), level > old
        if old and still_active:
            return old, False
        return None

    for e in embalses:
        if e.fecha is None or (now - e.fecha).total_seconds() / 60.0 > stale_limit:
            continue
        where = html.escape(", ".join(x for x in (e.poblacion, e.provincia) if x))
        name = html.escape(e.nombre)
        flag = f" ⚠️ dato con indicador de calidad {e.estado_volumen}" if e.estado_volumen else ""

        pct = e.llenado_pct
        if pct is not None:
            gap = e.distancia_vertido_m
            level = 2 if pct >= cfg.saih_embalse_fill_crit_pct else 1 if pct >= cfg.saih_embalse_fill_pct else 0
            if level and gap is not None and gap > _EMBALSE_MAX_GAP_TO_SPILL_M:
                inconsistent.append(f"{e.nombre} ({pct:.0f} % pero {gap:.0f} m bajo el vertido)")
            else:
                d = decide(f"fill::{e.id}", level, 1, pct >= cfg.saih_embalse_fill_pct - _FILL_HYSTERESIS_POINTS)
                if d:
                    near = f", a {gap:.1f} m del vertido" if gap is not None and gap >= 0 else (
                        f", {-gap:.1f} m POR ENCIMA del nivel de vertido" if gap is not None else "")
                    tag = "CRÍTICO" if d[0] == 2 else "alto"
                    line = (
                        f"🏞️ {name} ({where}): llenado {tag} {pct:.1f} % "
                        f"({e.volumen_hm3:.1f} de {e.volumen_nmn_hm3:.1f} hm³{near}), medido {_format_local(e.fecha)}{flag}"
                    )
                    out[f"fill::{e.id}"] = (d[0], line, pct / cfg.saih_embalse_fill_pct, d[1])

        if e.umbrales_salida and e.entrada_m3s is not None:
            level = sum(1 for t in e.umbrales_salida if e.entrada_m3s >= t)
            d = decide(f"in::{e.id}", level, min_level, e.entrada_m3s >= _CAUDAL_HYSTERESIS * e.umbrales_salida[min_level - 1])
            if d:
                th = e.umbrales_salida
                line = (
                    f"💧 {name} ({where}): entrada de {e.entrada_m3s:.1f} m³/s, nivel {_CAUDAL_LEVELS[d[0] - 1].upper()} "
                    f"respecto a los umbrales del río aguas abajo ({th[0]:g}/{th[1]:g}/{th[2]:g}), medido {_format_local(e.fecha)}"
                )
                out[f"in::{e.id}"] = (d[0], line, e.entrada_m3s / th[0], d[1])
    return out, inconsistent


def _load_state(state_file: Path) -> dict:
    try:
        data = json.loads(state_file.read_text(encoding="utf-8"))
    except (FileNotFoundError, json.JSONDecodeError):
        data = {}
    data.setdefault("points", {})
    data.setdefault("points_last_check", None)
    data.setdefault("health", {})
    data.setdefault("saih", {})
    data.setdefault("saih_caudales", {})
    data.setdefault("saih_embalses", {})
    data.setdefault("aemet_obs", {})
    data.setdefault("aemet_key", {})
    data.setdefault("aemet", {}).setdefault("rss", {})
    data["aemet"].setdefault("api", {})
    return data


def _save_state(state_file: Path, state: dict) -> None:
    try:
        state_file.write_text(json.dumps(state, ensure_ascii=False, indent=2), encoding="utf-8")
    except OSError as exc:
        logger.warning("No se pudo persistir el estado en %s: %s", state_file, exc)


def _format_local(moment: dt.datetime) -> str:
    try:
        from zoneinfo import ZoneInfo

        local = moment.astimezone(ZoneInfo("Europe/Madrid"))
    except Exception:  # falta tzdata en el sistema: se muestra en UTC en vez de fallar
        local = moment
    return local.strftime("%d-%m-%Y %H:%M")


def _timestamp_line(now: dt.datetime) -> str:
    return f"🕐 {_format_local(now)}"


def _build_message(title: str, lines: List[str], now: dt.datetime) -> str:
    header = f"<b>⚠️ {title}</b>\n{_timestamp_line(now)}"
    return header + "\n" + "\n".join(lines)


_TELEGRAM_PART_CHARS = 3800  # Telegram admite 4096; margen para la cabecera repetida y el «(i/n)»


def _split_message(message: str, limit: int = _TELEGRAM_PART_CHARS) -> List[str]:
    """Parte un mensaje largo en trozos de <= `limit` caracteres, SIEMPRE por líneas completas.

    Antes notify.py lo TRUNCABA a 4096: en un episodio fuerte (8 puntos x varias horas x lluvia/viento)
    el mensaje de puntos llegaba a ~20.000 caracteres, el usuario solo recibía el primer 20 % y el
    resto quedaba anotado como «ya avisado». Cada trozo repite la cabecera (título + hora) y añade «(i/n)».
    Un mensaje corto sale idéntico a antes."""
    if len(message) <= limit:
        return [message]
    lines = message.split("\n")
    title, stamp, body = lines[0], lines[1], lines[2:]
    budget = limit - len(title) - len(stamp) - 20
    parts: List[List[str]] = [[]]
    size = 0
    for line in body:
        if len(line) > budget:
            line = line[: budget - 1] + "…"
        if parts[-1] and size + len(line) + 1 > budget:
            parts.append([])
            size = 0
        parts[-1].append(line)
        size += len(line) + 1
    n = len(parts)
    return [f"{title} ({i}/{n})\n{stamp}\n" + "\n".join(p) for i, p in enumerate(parts, 1)]


def _notify_or_log(cfg: Config, message: str, dry_run: bool) -> bool:
    if dry_run:
        logger.info("[DRY-RUN] Mensaje que se habría enviado:\n%s", message)
        return False
    try:
        for i, part in enumerate(_split_message(message)):
            if i:
                time.sleep(1.0)  # Telegram limita ~1 mensaje/s por chat
            send_telegram_message(cfg.telegram_token, cfg.telegram_chat_id, part)
        return True
    except TelegramNotifyError as exc:
        logger.error("No se pudo notificar por Telegram: %s", exc)
        return False


_LEVEL_ORDER = ("verde", "amarillo", "naranja", "rojo")


def _levels_summary(avisos: List["AemetAviso"]) -> str:
    """Recuento por nivel para el resumen del log, p.ej. ' (verde 12, amarillo 4)'.

    Solo informativo: permite comparar AEMET RSS y AEMET API en igualdad (la API incluye
    el nivel verde, que el RSS no lista). Devuelve '' si no hay avisos.
    """
    counts: Dict[str, int] = {}
    for aviso in avisos:
        counts[aviso.level] = counts.get(aviso.level, 0) + 1
    if not counts:
        return ""
    ordered = [lvl for lvl in _LEVEL_ORDER if lvl in counts] + sorted(l for l in counts if l not in _LEVEL_ORDER)
    return " (" + ", ".join(f"{lvl} {counts[lvl]}" for lvl in ordered) + ")"


_SOURCE_LABELS = {
    "aemet_rss": "AEMET RSS",
    "aemet_api": "AEMET API",
    "open_meteo": "Open-Meteo (previsión)",
    "open_meteo_flood": "Open-Meteo (caudales)",
    "aemet_obs": "AEMET observaciones (lluvia medida)",
    "saih_lluvia": "SAIH Júcar (lluvia medida)",
    "saih_caudales": "SAIH Júcar (caudales medidos)",
    "saih_embalses": "SAIH Júcar (embalses)",
}


def _update_health(
    old_health: Dict[str, dict],
    source: str,
    failure_detail: Optional[str],
    now: dt.datetime,
    threshold: int,
) -> Tuple[dict, Optional[str]]:
    """Cuenta fallos consecutivos de una fuente y devuelve (entrada_nueva, mensaje|None).

    Avisa UNA vez al llegar a `threshold` ejecuciones seguidas fallando, y UNA vez
    cuando se recupera. Un fallo puntual no genera ruido, pero una fuente muerta
    ya no puede pasar desapercibida (silencio != "todo va bien").
    """
    entry = old_health.get(source) or {"consecutive_failures": 0, "since": None, "alerted": False}
    label = _SOURCE_LABELS.get(source, source)

    if failure_detail:
        count = int(entry.get("consecutive_failures", 0)) + 1
        since = entry.get("since") or now.isoformat()
        alerted = bool(entry.get("alerted", False))
        message = None
        if count >= threshold and not alerted:
            since_txt = _format_local(dt.datetime.fromisoformat(since))
            message = (
                f"🔴 Fuente «{label}» sin respuesta válida desde {since_txt} "
                f"({count} comprobaciones seguidas). Detalle: {failure_detail}. "
                f"Las demás fuentes siguen activas."
            )
            alerted = True
        return {"consecutive_failures": count, "since": since, "alerted": alerted}, message

    message = f"🟢 Fuente «{label}» recuperada: vuelve a responder con normalidad." if entry.get("alerted") else None
    return {"consecutive_failures": 0, "since": None, "alerted": False}, message


def run(cfg: Config, *, dry_run: bool) -> int:
    now = dt.datetime.now(dt.timezone.utc)
    old_state = _load_state(cfg.state_file)
    old_health: Dict[str, dict] = old_state["health"]
    new_health: Dict[str, dict] = dict(old_health)
    new_state: dict = {
        "points": {},
        "points_last_check": old_state.get("points_last_check"),
        "health": new_health,
        "aemet": {"rss": {}, "api": {}},
    }
    health_messages: List[str] = []
    failures_this_run: List[str] = []

    def record_health(source: str, failure_detail: Optional[str]) -> None:
        entry, message = _update_health(old_health, source, failure_detail, now, cfg.source_failure_alert_after)
        new_health[source] = entry
        if message:
            health_messages.append(message)
        if failure_detail:
            failures_this_run.append(_SOURCE_LABELS.get(source, source))

    # --- AEMET vía RSS: siempre se consulta, sin API key ---
    rss = check_aemet_avisos_rss()
    rss_messages, new_state["aemet"]["rss"] = _process_aemet_source(
        rss.avisos,
        old_state["aemet"]["rss"],
        cfg.aemet_min_severity,
        cfg.aemet_repeat_interval_hours,
        now,
        rss.failed_scopes,
    )
    record_health("aemet_rss", f"feeds sin respuesta: {', '.join(sorted(rss.failed_scopes))}" if rss.failed else None)

    key_expiry: Optional[dt.datetime] = aemet_key_expiry(cfg.aemet_api_key) if cfg.aemet_api_key else None
    key_expired = bool(key_expiry and now >= key_expiry)

    # --- AEMET vía API: solo si hay key; si no, se conserva el estado tal cual ---
    api_skipped = bool(cfg.aemet_api_key) and not _is_due(
        old_state.get("aemet_api_last_check"), now, cfg.aemet_api_interval_minutes
    )
    new_state["aemet_api_last_check"] = old_state.get("aemet_api_last_check")
    if api_skipped:
        # Aún no toca: no se consulta ni se toca la salud (un fallo cuenta UNA vez por intervalo, no por reloj).
        api = FetchResult(avisos=[])
        api_messages = []
        new_state["aemet"]["api"] = old_state["aemet"]["api"]
    elif cfg.aemet_api_key:
        new_state["aemet_api_last_check"] = now.isoformat()  # también si falla: no se martillea una API que dice 429
        api = check_aemet_avisos_api(cfg.aemet_api_key)
        api_messages, new_state["aemet"]["api"] = _process_aemet_source(
            api.avisos,
            old_state["aemet"]["api"],
            cfg.aemet_min_severity,
            cfg.aemet_repeat_interval_hours,
            now,
            api.failed_scopes,
        )
        record_health(
            "aemet_api",
            (
                "la clave de AEMET ha caducado (renuévala)"
                if key_expired
                else "la API no respondió o devolvió datos no válidos"
            )
            if api.failed
            else None,
        )
    else:
        api = FetchResult(avisos=[])
        api_messages = []
        new_state["aemet"]["api"] = old_state["aemet"]["api"]

    # --- Caducidad de la clave de AEMET (dura 3 meses): avisos escalonados a 14/7/3/1 días y al caducar ---
    new_state["aemet_key"] = old_state["aemet_key"]
    if key_expiry:
        stage = aemet_key_stage(key_expiry, now)
        prev = old_state["aemet_key"]
        prev_stage = prev.get("stage", 0) if prev.get("exp") == key_expiry.isoformat() else 0  # clave nueva: se reinicia
        new_state["aemet_key"] = {"exp": key_expiry.isoformat(), "stage": max(stage, prev_stage)}
        if stage > prev_stage:
            health_messages.append(aemet_key_message(key_expiry, now, stage))

    # --- SAIH Júcar: lluvia MEDIDA (lo que ya ha caído, también en las cabeceras de
    # cuenca de Cuenca/Teruel/Albacete). Barato (una sola página), se consulta en toda
    # ejecución como AEMET: la lluvia observada aguas arriba es la señal más temprana. ---
    saih_lines: List[str] = []
    saih_summary = "desactivado (SAIH_ENABLED=false)"
    new_state["saih"] = old_state["saih"]
    if cfg.saih_enabled:
        try:
            saih_estaciones = fetch_saih_lluvia(cfg.saih_user_agent)
        except (requests.RequestException, ValueError) as exc:
            logger.warning("No se pudo consultar/parsear el SAIH Júcar: %s", exc)
            record_health("saih_lluvia", str(exc))
            saih_summary = "FALLÓ (ver aviso)"
        else:
            stale = saih_freshness_problem(saih_estaciones, now, cfg.saih_max_staleness_minutes)
            record_health("saih_lluvia", stale)
            if stale:
                # Responde pero con datos viejos: no se alerta con ellos y se conserva el estado.
                logger.warning("SAIH Júcar con datos no actualizados: %s", stale)
                saih_summary = f"datos NO actualizados ({stale})"
            else:
                saih_alerts = find_saih_alerts(saih_estaciones, cfg)
                new_saih: Dict[str, str] = {}
                fresh_alerts: List[Tuple[float, str]] = []
                for sid, (signature, line, intensity) in saih_alerts.items():
                    new_saih[sid] = signature
                    if old_state["saih"].get(sid) != signature:
                        fresh_alerts.append((intensity, line))
                fresh_alerts.sort(key=lambda x: x[0], reverse=True)
                saih_lines = [line for _, line in fresh_alerts[:10]]
                if len(fresh_alerts) > 10:
                    saih_lines.append(f"… y {len(fresh_alerts) - 10} estaciones más sobre umbral")
                new_state["saih"] = new_saih
                newest = max(e.fecha for e in saih_estaciones if e.fecha)
                saih_summary = (
                    f"{len(saih_estaciones)} estaciones, {len(saih_alerts)} sobre umbral, "
                    f"dato de hace {int((now - newest).total_seconds() / 60)} min"
                )

    # --- SAIH Júcar: CAUDALES medidos (ríos y salidas de embalse) contra los umbrales
    # oficiales de cada estación. Otra página, otra petición: si falla, es una fuente
    # caída aparte y no arrastra a la de lluvia. ---
    caudal_lines: List[str] = []
    caudal_summary = "desactivado (SAIH_ENABLED=false)"
    new_state["saih_caudales"] = old_state["saih_caudales"]
    if cfg.saih_enabled:
        try:
            aforos = fetch_saih_aforos(cfg.saih_user_agent)
        except (requests.RequestException, ValueError) as exc:
            logger.warning("No se pudo consultar/parsear los caudales del SAIH Júcar: %s", exc)
            record_health("saih_caudales", str(exc))
            caudal_summary = "FALLÓ (ver aviso)"
        else:
            stale = saih_aforos_freshness_problem(aforos, now, cfg.saih_max_staleness_minutes)
            record_health("saih_caudales", stale)
            if stale:
                logger.warning("SAIH Júcar (caudales) con datos no actualizados: %s", stale)
                caudal_summary = f"datos NO actualizados ({stale})"
            else:
                caudal_alerts = find_saih_caudal_alerts(aforos, cfg, now, old_state["saih_caudales"])
                new_state["saih_caudales"] = {k: v[0] for k, v in caudal_alerts.items()}
                fresh = sorted((v for v in caudal_alerts.values() if v[3]), key=lambda v: v[2], reverse=True)
                caudal_lines = [v[1] for v in fresh[:10]]
                if len(fresh) > 10:
                    caudal_lines.append(f"… y {len(fresh) - 10} caudales más sobre umbral")
                newest = max(a.fecha for a in aforos if a.fecha)
                caudal_summary = (
                    f"{len(aforos)} aforos, {len(caudal_alerts)} sobre umbral, "
                    f"dato de hace {int((now - newest).total_seconds() / 60)} min"
                )

    # --- SAIH Júcar: EMBALSES (llenado y caudal de entrada). Tercera página, tercera
    # fuente independiente (su propio aviso de caída si falla). ---
    embalse_lines: List[str] = []
    embalse_summary = "desactivado (SAIH_ENABLED=false)"
    new_state["saih_embalses"] = old_state["saih_embalses"]
    if cfg.saih_enabled:
        try:
            embalses = fetch_saih_embalses(cfg.saih_user_agent)
        except (requests.RequestException, ValueError) as exc:
            logger.warning("No se pudo consultar/parsear los embalses del SAIH Júcar: %s", exc)
            record_health("saih_embalses", str(exc))
            embalse_summary = "FALLÓ (ver aviso)"
        else:
            stale = saih_embalses_freshness_problem(embalses, now, cfg.saih_max_staleness_minutes)
            record_health("saih_embalses", stale)
            if stale:
                logger.warning("SAIH Júcar (embalses) con datos no actualizados: %s", stale)
                embalse_summary = f"datos NO actualizados ({stale})"
            else:
                embalse_alerts, inconsistent = find_saih_embalse_alerts(embalses, cfg, now, old_state["saih_embalses"])
                for item in inconsistent:
                    logger.warning("Embalse con datos incoherentes (ignorado para alertar): %s", item)
                new_state["saih_embalses"] = {k: v[0] for k, v in embalse_alerts.items()}
                fresh = sorted((v for v in embalse_alerts.values() if v[3]), key=lambda v: v[2], reverse=True)
                embalse_lines = [v[1] for v in fresh[:10]]
                if len(fresh) > 10:
                    embalse_lines.append(f"… y {len(fresh) - 10} avisos de embalses más")
                newest = max(e.fecha for e in embalses if e.fecha)
                embalse_summary = (
                    f"{len(embalses)} embalses, {len(embalse_alerts)} en alerta"
                    f"{f', {len(inconsistent)} con datos incoherentes' if inconsistent else ''}, "
                    f"dato de hace {int((now - newest).total_seconds() / 60)} min"
                )

    # --- Open-Meteo: previsión por punto (varios modelos) + caudales (Flood API) ---
    # El timer puede correr cada 10 min para que AEMET (barato: RSS/API) se
    # revise con poco margen, pero el pronóstico no cambia tan rápido y
    # consultarlo cada 10 min multiplicaría por 3 las llamadas sin aportar nada.
    # Por eso esta sección solo se ejecuta de verdad cada POINTS_CHECK_INTERVAL_MINUTES
    # (30 por defecto); el resto de ejecuciones reutiliza el estado anterior sin hacer fetch.
    last_check_raw = old_state.get("points_last_check")
    should_check_points = True
    if last_check_raw:
        elapsed_minutes = (now - dt.datetime.fromisoformat(last_check_raw)).total_seconds() / 60.0
        should_check_points = elapsed_minutes >= cfg.points_check_interval_minutes

    new_point_lines: List[str] = []
    models_with_data: set = set()
    forecast_failed: List[str] = []
    flood_failed: List[str] = []

    if should_check_points:
        current: Dict[str, List[str]] = {}
        failed_keys: set = set()

        for name, lat, lon in cfg.points:
            try:
                forecast = fetch_forecast(lat, lon, cfg.open_meteo_models)
            except requests.RequestException as exc:
                logger.error("Fallo al consultar Open-Meteo (previsión) para %s: %s", name, exc)
                forecast_failed.append(name)
                failed_keys.add(f"point::{name}")
            else:
                series = extract_model_series(forecast.get("hourly", {}), cfg.forecast_hours)
                if not series:
                    logger.error("Open-Meteo no devolvió datos de ningún modelo para %s", name)
                    forecast_failed.append(f"{name} (sin datos de ningún modelo)")
                    failed_keys.add(f"point::{name}")
                else:
                    models_with_data.update(series.keys())
                    alerts = find_alerts_for_point(name, forecast, cfg)
                    if alerts:
                        current[f"point::{name}"] = alerts

            if cfg.flood_enabled:
                try:
                    flood = fetch_flood(lat, lon)
                except requests.RequestException as exc:
                    logger.error("Fallo al consultar Open-Meteo (caudales) para %s: %s", name, exc)
                    flood_failed.append(name)
                    failed_keys.add(f"flood::{name}")
                else:
                    flood_line = find_flood_alert_for_point(name, flood, cfg)
                    if flood_line:
                        current[f"flood::{name}"] = [flood_line]

        for key, alerts in current.items():
            signature = "|".join(alerts)
            new_state["points"][key] = signature
            if old_state["points"].get(key) != signature:
                new_point_lines.extend(alerts)
        # Si una consulta falló no se sabe si la condición sigue o no: se conserva
        # su firma anterior para no duplicar el aviso cuando la fuente se recupere.
        for key in failed_keys:
            if key in old_state["points"] and key not in new_state["points"]:
                new_state["points"][key] = old_state["points"][key]

        new_state["points_last_check"] = now.isoformat()
        record_health(
            "open_meteo",
            f"{len(forecast_failed)} de {len(cfg.points)} puntos sin previsión ({'; '.join(forecast_failed)})"
            if forecast_failed
            else None,
        )
        if cfg.flood_enabled:
            record_health(
                "open_meteo_flood",
                f"{len(flood_failed)} de {len(cfg.points)} puntos sin caudal ({'; '.join(flood_failed)})"
                if flood_failed
                else None,
            )
    else:
        # Aún no toca: se conserva el estado de puntos tal cual (ni fetch ni reenvío).
        new_state["points"] = old_state["points"]

    # --- AEMET observaciones (estaciones): lluvia MEDIDA, misma clave que los avisos. En modo
    # "log" solo se resume en el log (para validar zona horaria y cobertura antes de avisar);
    # en "notify" avisa por Telegram y cuenta como fuente (aviso si cae 3 veces seguidas). ---
    obs_lines: List[str] = []
    obs_summary = "desactivadas (sin AEMET_API_KEY)" if not cfg.aemet_api_key else "desactivadas (AEMET_OBS_MODE=off)"
    new_state["aemet_obs"] = old_state["aemet_obs"]
    new_state["aemet_obs_last_check"] = old_state.get("aemet_obs_last_check")
    obs_due = _is_due(old_state.get("aemet_obs_last_check"), now, cfg.aemet_obs_interval_minutes)
    if cfg.aemet_api_key and cfg.aemet_obs_mode != "off" and not obs_due:
        obs_summary = "omitidas (aún no toca, ver AEMET_OBS_INTERVAL_MINUTES)"
    elif cfg.aemet_api_key and cfg.aemet_obs_mode != "off":
        new_state["aemet_obs_last_check"] = now.isoformat()
        obs_notify = cfg.aemet_obs_mode == "notify"
        obs_tag = "" if obs_notify else " [solo log]"
        try:
            obs_all = fetch_aemet_observaciones(cfg.aemet_api_key)
        except (requests.RequestException, ValueError) as exc:
            logger.warning("No se pudieron consultar/parsear las observaciones de AEMET: %s", _redact(exc))
            if key_expired:
                obs_summary = "CLAVE CADUCADA"
            else:
                obs_summary = f"FALLÓ (ver aviso){obs_tag}"
            if obs_notify and not key_expired:  # con la clave caducada ya avisa la fuente "AEMET API"
                record_health("aemet_obs", _redact(exc))
        else:
            obs_near = select_obs_near_points(obs_all, cfg.points, cfg.aemet_obs_radius_km)
            stale = aemet_obs_freshness_problem([e for e, _, _ in obs_near], now, cfg.aemet_obs_max_staleness_minutes)
            if obs_notify:
                record_health("aemet_obs", stale)
            if stale:
                logger.warning("AEMET observaciones con datos no válidos/actualizados: %s", stale)
                obs_summary = f"{len(obs_all)} estaciones en total, datos NO válidos ({stale}){obs_tag}"
            else:
                obs_alerts = find_aemet_obs_alerts(obs_near, cfg)
                with_rain = [t for t in obs_near if t[0].lluvia_1h is not None]
                max_1h = max((t for t in obs_near if t[0].lluvia_1h is not None), key=lambda t: t[0].lluvia_1h, default=None)
                max_12h = max((t for t in obs_near if t[0].lluvia_12h is not None), key=lambda t: t[0].lluvia_12h, default=None)
                newest = max(e.fecha for e, _, _ in obs_near)
                n_sub = sum(1 for e, _, _ in obs_near if e.subhoraria)
                obs_summary = (
                    f"{len(obs_near)} estaciones cercanas de {len(obs_all)} ({len(with_rain)} con pluviómetro), "
                    f"máx 1 h: {f'{max_1h[0].lluvia_1h:.1f} mm ({max_1h[0].nombre})' if max_1h else 'sin dato'}, "
                    f"máx 12 h: {f'{max_12h[0].lluvia_12h:.1f} mm ({max_12h[0].nombre})' if max_12h else 'sin dato'}, "
                    f"horas de datos por estación: {min(e.horas for e, _, _ in obs_near)}-{max(e.horas for e, _, _ in obs_near)}, "
                    f"dato de hace {int((now - newest).total_seconds() / 60)} min, "
                    f"{len(obs_alerts)} sobre umbral{obs_tag}"
                    + (f", {n_sub} con lecturas sub-horarias" if n_sub else "")
                )
                if obs_notify:
                    new_obs: Dict[str, str] = {}
                    fresh_obs: List[Tuple[float, str]] = []
                    for sid, (signature, line, intensity) in obs_alerts.items():
                        new_obs[sid] = signature
                        if old_state["aemet_obs"].get(sid) != signature:
                            fresh_obs.append((intensity, line))
                    fresh_obs.sort(key=lambda x: x[0], reverse=True)
                    obs_lines = [line for _, line in fresh_obs[:10]]
                    if len(fresh_obs) > 10:
                        obs_lines.append(f"… y {len(fresh_obs) - 10} estaciones más sobre umbral")
                    new_state["aemet_obs"] = new_obs
                else:
                    for _, line, _ in sorted(obs_alerts.values(), key=lambda v: v[2], reverse=True)[:10]:
                        logger.info("AEMET observaciones (solo log) sobre umbral: %s", line)

    # --- Envío: RSS primero, luego (tras un margen) la vía API, luego los puntos,
    # y por último el estado de las fuentes. Mensajes separados a propósito, para
    # poder comparar que ambas fuentes de AEMET categorizan igual una misma
    # situación en vez de fundirlo todo en un solo texto. ---
    if rss_messages:
        ok = _notify_or_log(cfg, _build_message("Aviso AEMET — vía RSS", rss_messages, now), dry_run)
        if not ok and not dry_run:
            new_state["aemet"]["rss"] = old_state["aemet"]["rss"]  # reintentar en la próxima ejecución

    if api_messages:
        if not dry_run and cfg.aemet_source_stagger_seconds > 0:
            time.sleep(cfg.aemet_source_stagger_seconds)
        ok = _notify_or_log(cfg, _build_message("Aviso AEMET — vía API", api_messages, now), dry_run)
        if not ok and not dry_run:
            new_state["aemet"]["api"] = old_state["aemet"]["api"]

    if obs_lines:
        ok = _notify_or_log(cfg, _build_message("Lluvia medida — AEMET (estaciones)", obs_lines, now), dry_run)
        if not ok and not dry_run:
            new_state["aemet_obs"] = old_state["aemet_obs"]

    if saih_lines:
        ok = _notify_or_log(cfg, _build_message("Lluvia medida — SAIH Júcar", saih_lines, now), dry_run)
        if not ok and not dry_run:
            new_state["saih"] = old_state["saih"]

    if caudal_lines:
        ok = _notify_or_log(cfg, _build_message("Caudales medidos — SAIH Júcar", caudal_lines, now), dry_run)
        if not ok and not dry_run:
            new_state["saih_caudales"] = old_state["saih_caudales"]

    if embalse_lines:
        ok = _notify_or_log(cfg, _build_message("Embalses — SAIH Júcar", embalse_lines, now), dry_run)
        if not ok and not dry_run:
            new_state["saih_embalses"] = old_state["saih_embalses"]

    if new_point_lines:
        ok = _notify_or_log(
            cfg, _build_message("Alerta meteorológica — Comunidad Valenciana", new_point_lines, now), dry_run
        )
        if not ok and not dry_run:
            new_state["points"] = old_state["points"]

    if health_messages:
        ok = _notify_or_log(cfg, _build_message("Estado de las fuentes de datos", health_messages, now), dry_run)
        if not ok and not dry_run:
            new_state["health"] = old_health  # reintentar el aviso en la próxima ejecución
            new_state["aemet_key"] = old_state["aemet_key"]

    if not dry_run:
        _save_state(cfg.state_file, new_state)

    # Resumen final SIEMPRE visible, aunque no haya nada que notificar — para
    # poder confirmar que la ejecución llegó hasta el final y de verdad
    # consultó las fuentes, en vez de quedarse en silencio sin explicación.
    if not should_check_points:
        open_meteo_txt = "omitido (aún no toca, ver POINTS_CHECK_INTERVAL_MINUTES)"
    else:
        flood_txt = (
            "caudales desactivados"
            if not cfg.flood_enabled
            else f"caudales {len(cfg.points) - len(flood_failed)}/{len(cfg.points)} puntos OK"
        )
        open_meteo_txt = (
            f"previsión {len(cfg.points) - len(forecast_failed)}/{len(cfg.points)} puntos OK, "
            f"modelos con datos: {', '.join(sorted(models_with_data)) or 'ninguno'}, {flood_txt}"
        )
    logger.info(
        "Ejecución completada | AEMET RSS: %d avisos vistos%s, %d a notificar | AEMET API: %s | SAIH lluvia: %s | SAIH caudales: %s | SAIH embalses: %s | AEMET observaciones: %s | Open-Meteo: %s | "
        "%d líneas de puntos a notificar | Fuentes con fallo en esta ejecución: %s",
        len(rss.avisos),
        _levels_summary(rss.avisos)
        + (f" (feeds caídos: {', '.join(sorted(rss.failed_scopes))})" if rss.failed else ""),
        len(rss_messages),
        (
            f"{len(api.avisos)} avisos vistos{_levels_summary(api.avisos)}{' (FALLÓ)' if api.failed else ''}, {len(api_messages)} a notificar"
            + (f", clave caduca en {int((key_expiry - now).total_seconds() // 86400)} d" if key_expiry and not key_expired else "")
            + (", CLAVE CADUCADA" if key_expired else "")
            if cfg.aemet_api_key and not api_skipped
            else "omitido (aún no toca, ver AEMET_API_INTERVAL_MINUTES)"
            if api_skipped
            else "desactivada (sin AEMET_API_KEY)"
        ),
        saih_summary,
        caudal_summary,
        embalse_summary,
        obs_summary,
        open_meteo_txt,
        len(new_point_lines),
        ", ".join(failures_this_run) or "ninguna",
    )

    return 1 if failures_this_run else 0


def main() -> int:
    logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
    parser = argparse.ArgumentParser(description="Alerta meteorológica Comunidad Valenciana por Telegram")
    parser.add_argument("--dry-run", action="store_true", help="No envía nada a Telegram, solo loguea")
    args = parser.parse_args()

    try:
        cfg = load_config()
    except ConfigError as exc:
        logger.error(str(exc))
        return 2

    return run(cfg, dry_run=args.dry_run)


if __name__ == "__main__":
    sys.exit(main())
