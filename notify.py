"""Cliente mínimo para enviar notificaciones vía Telegram Bot API.

Pensado para ejecutarse sin dependencias pesadas: solo usa `requests`.
Incluye reintentos con backoff exponencial para tolerar fallos de red
transitorios, típicos en una VM con salida a internet compartida.
"""
from __future__ import annotations

import logging
import time
from typing import Final, Optional

import requests

logger = logging.getLogger(__name__)

_TELEGRAM_API_BASE: Final[str] = "https://api.telegram.org"
_MAX_RETRIES: Final[int] = 3
_BACKOFF_BASE_SECONDS: Final[float] = 2.0
_REQUEST_TIMEOUT_SECONDS: Final[float] = 10.0
_MAX_MESSAGE_LENGTH: Final[int] = 4096  # límite duro de la API de Telegram


class TelegramNotifyError(RuntimeError):
    """Se lanza cuando no fue posible entregar la notificación tras reintentar."""


def send_telegram_message(token: str, chat_id: str, text: str, *, parse_mode: str = "HTML") -> None:
    """Envía `text` al chat de Telegram indicado, con reintentos.

    No lanza excepción por fallos transitorios hasta agotar los reintentos;
    el llamador decide qué hacer si finalmente falla (normalmente: loguear
    y seguir, nunca tumbar el proceso completo solo por un fallo de notificación).
    """
    if len(text) > _MAX_MESSAGE_LENGTH:
        text = text[: _MAX_MESSAGE_LENGTH - 20] + "\n…(truncado)"

    url = f"{_TELEGRAM_API_BASE}/bot{token}/sendMessage"
    payload = {"chat_id": chat_id, "text": text, "parse_mode": parse_mode}

    last_error: Optional[Exception] = None
    for attempt in range(1, _MAX_RETRIES + 1):
        try:
            response = requests.post(url, data=payload, timeout=_REQUEST_TIMEOUT_SECONDS)
            response.raise_for_status()
            body = response.json()
            if not body.get("ok", False):
                raise TelegramNotifyError(f"Telegram respondió ok=false: {body}")
            logger.info("Notificación de Telegram enviada correctamente (intento %d)", attempt)
            return
        except (requests.RequestException, TelegramNotifyError) as exc:
            last_error = exc
            logger.warning("Fallo al enviar a Telegram (intento %d/%d): %s", attempt, _MAX_RETRIES, exc)
            if attempt < _MAX_RETRIES:
                time.sleep(_BACKOFF_BASE_SECONDS ** attempt)

    raise TelegramNotifyError(f"No se pudo notificar tras {_MAX_RETRIES} intentos") from last_error
