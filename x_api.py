# SPDX-License-Identifier: AGPL-3.0-or-later
"""Isolated X GraphQL wire client, response parsers, OCR runner, and DevTools cURL parser.

All volatile X GraphQL constants, JSON paths, entity splicing, thread/reply
tree assembly, unauthenticated pbs.twimg.com + tesseract OCR helpers, and
DevTools 'Copy as cURL' extraction live exclusively in this module so X wire
churn stays isolated from SQLite storage, Markdown triage, and the curses UI
in `xskim.py`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
import gzip
import html
import http.client
import io
import json
import os
import re
import shutil
import ssl
import subprocess
import time
from typing import Any, Callable, Iterable
import urllib.error
import urllib.parse
import urllib.request
import zlib

FEEDS: tuple[str, ...] = ("for_you", "following")
FEED_LABELS: dict[str, str] = {
    "for_you": "For You",
    "following": "Following",
}

DEFAULT_BEARER_TOKEN = (
    "AAAAAAAAAAAAAAAAAAAAANRILgAAAAAAnNwIzUejRCOuH5E6I8xnZz4puTs"
    "%3D1Zv7ttfk8LF81IUq16cHjhLTvJu4FA33AGWWjCpTnA"
)
DEFAULT_USER_AGENT = (
    "Mozilla/5.0 (X11; Linux x86_64; rv:132.0) Gecko/20100101 Firefox/132.0"
)

DEFAULT_QUERY_IDS: dict[str, str] = {
    "HomeTimeline": "KmJCeZ__ef1fNos7tKN_fg",
    "HomeLatestTimeline": "IVA5BUbeYPTrpYekQH7jiA",
    "TweetDetail": "dQDdKtt882nl-Km98FJGSQ",
}
VALID_OPERATIONS = frozenset(DEFAULT_QUERY_IDS.keys())
ALLOWED_CURL_HOSTS = frozenset({"x.com", "api.x.com", "twitter.com", "api.twitter.com"})
ALLOWED_IMAGE_HOSTS = frozenset({"pbs.twimg.com"})

MAX_OCR_IMAGE_BYTES = 15 * 1024 * 1024
MAX_GRAPHQL_COMPRESSED_BYTES = 16 * 1024 * 1024
MAX_GRAPHQL_JSON_BYTES = 32 * 1024 * 1024
_MAX_ERROR_DETAIL_BYTES = 256 * 1024
OCR_FETCH_TIMEOUT = 15
OCR_TESSERACT_TIMEOUT = 20

FEED_OPERATIONS: dict[str, str] = {
    "for_you": "HomeTimeline",
    "following": "HomeLatestTimeline",
}

FOR_YOU_MAX_POSTS = 80

DEFAULT_FEATURES: dict[str, bool] = {
    "rweb_video_screen_enabled": False,
    "profile_label_improvements_pcf_label_in_post_enabled": True,
    "rweb_tipjar_consumption_enabled": True,
    "responsive_web_graphql_exclude_directive_enabled": True,
    "verified_phone_label_enabled": False,
    "creator_subscriptions_tweet_preview_api_enabled": True,
    "responsive_web_graphql_timeline_navigation_enabled": True,
    "responsive_web_graphql_skip_user_profile_image_extensions_enabled": False,
    "premium_content_api_read_enabled": False,
    "communities_web_enable_tweet_community_results_fetch": True,
    "c9s_tweet_anatomy_moderator_badge_enabled": True,
    "responsive_web_grok_analyze_button_fetch_trends_enabled": False,
    "responsive_web_grok_analyze_post_followups_enabled": False,
    "responsive_web_jetfuel_frame": False,
    "responsive_web_grok_share_attachment_enabled": False,
    "responsive_web_grok_show_grok_translated_post": False,
    "responsive_web_grok_analysis_button_from_backend": False,
    "responsive_web_grok_image_annotation_enabled": False,
    "responsive_web_grok_community_note_auto_translation_is_enabled": False,
    "articles_preview_enabled": True,
    "responsive_web_edit_tweet_api_enabled": True,
    "graphql_is_translatable_rweb_tweet_is_translatable_enabled": True,
    "view_counts_everywhere_api_enabled": True,
    "longform_notetweets_consumption_enabled": True,
    "responsive_web_twitter_article_tweet_consumption_enabled": True,
    "tweet_awards_web_tipping_enabled": False,
    "creator_subscriptions_quote_tweet_preview_enabled": False,
    "freedom_of_speech_not_reach_fetch_enabled": True,
    "standardized_nudges_misinfo": True,
    "tweet_with_visibility_results_prefer_gql_limited_actions_policy_enabled": True,
    "rweb_video_timestamps_enabled": True,
    "longform_notetweets_rich_text_read_enabled": True,
    "longform_notetweets_inline_media_enabled": True,
    "responsive_web_enhance_cards_enabled": False,
    "rweb_lists_timeline_redesign_enabled": True,
    "payments_enabled": False,
}

TWEET_DETAIL_FIELD_TOGGLES: dict[str, bool] = {
    "withArticleRichContentState": True,
    "withArticlePlainText": True,
    "withGrokAnalyze": False,
    "withDisallowedReplyControls": False,
}

_VALID_QID_RE = re.compile(r"^[A-Za-z0-9_-]+$")
_GRAPHQL_PATH_RE = re.compile(r"/i/api/graphql/([A-Za-z0-9_-]+)/([A-Za-z0-9_]+)")
_THREAD_CURSORS = frozenset({"ShowMore", "ShowMoreThreads", "Subbranch"})
_AUTH_ERROR_CODES = frozenset({32, 64, 135, 326})

# Explicit bidi overrides/isolates & C0/C1 controls stripped everywhere.
_UNSAFE_CTRL_BIDI_PROSE_RE = re.compile(
    "[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\u202a-\u202e\u2066-\u2069]"
)
# Identifiers/handles/URLs also strip implicit RTL/LTR marks (U+200E, U+200F, U+061C).
_UNSAFE_CTRL_BIDI_SINGLE_RE = re.compile(
    "[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\u202a-\u202e\u2066-\u2069\u200e\u200f\u061c]"
)


def sanitize_text(raw: str, *, allow_newlines: bool = True) -> str:
    """Strip C0/C1 terminal control bytes and Unicode bidi spoofing codepoints.

    Multi-line prose (`allow_newlines=True`) preserves implicit RTL/LTR directional
    marks (U+200E, U+200F, U+061C) for mixed-script punctuation while stripping all
    bidi overrides/isolates (U+202A..U+202E, U+2066..U+2069). Single-line fields
    (`allow_newlines=False`: IDs, handles, URLs, labels) strip implicit marks too.
    """
    if not raw:
        return ""
    s = raw.replace("\r\n", "\n").replace("\r", "\n")
    if not allow_newlines:
        s = (
            s.replace("\n", " ")
            .replace("\t", " ")
            .replace("\u2028", " ")
            .replace("\u2029", " ")
        )
        return _UNSAFE_CTRL_BIDI_SINGLE_RE.sub("", s)
    return _UNSAFE_CTRL_BIDI_PROSE_RE.sub("", s)


class AdapterError(RuntimeError):
    """Raised when X GraphQL or OCR requests fail."""


class AuthRejectedError(AdapterError):
    """Raised when X rejects session cookies (HTTP 401/403 or login redirect)."""


class NetworkTransientError(AdapterError):
    """Raised on transient network drops/DNS/timeouts so offline ticks avoid false error latches."""


class OCRPermanentError(AdapterError):
    """Raised when an image cannot be OCRed permanently (HTTP 403/404/410, oversize, or corrupt image)."""


_HEADER_CTRL_RE = re.compile(r"[\x00-\x1f\x7f-\x9f]")


def validate_header_value(raw: str, field_name: str) -> str:
    """Reject C0/C1/DEL control characters in HTTP header or credential fields."""
    if _HEADER_CTRL_RE.search(raw):
        raise ValueError(f"{field_name} contains invalid control characters")
    return raw.strip(" ")


@dataclass(frozen=True)
class XAuth:
    auth_token: str
    ct0: str
    bearer_token: str = DEFAULT_BEARER_TOKEN
    user_agent: str = DEFAULT_USER_AGENT

    def __post_init__(self) -> None:
        validate_header_value(self.auth_token, "auth_token")
        validate_header_value(self.ct0, "ct0")
        validate_header_value(self.bearer_token, "bearer_token")
        validate_header_value(self.user_agent, "user_agent")


@dataclass(frozen=True)
class CurlCapture:
    auth_token: str
    ct0: str
    user_agent: str = ""
    bearer_token: str = ""
    query_ids: dict[str, str] = field(default_factory=dict)
    features: dict[str, bool] = field(default_factory=dict)


def is_valid_query_id(qid: Any) -> bool:
    return isinstance(qid, str) and bool(_VALID_QID_RE.fullmatch(qid.strip()))


def clean_cookie_value(raw: str, expected_name: str) -> str:
    validate_header_value(raw, expected_name)
    s = raw.strip(" ").strip('"').strip("'")
    prefix = f"{expected_name}="
    if s.startswith(prefix):
        s = s[len(prefix) :].strip(" ")
    if ";" in s:
        s = s.split(";", 1)[0].strip(" ")
    return s


def diagnose_cookie_format(auth_token: str, ct0: str) -> str:
    """Return a non-secret hint if auth_token / ct0 look swapped or malformed."""
    at = auth_token.strip()
    c0 = ct0.strip()
    if at == c0:
        return "auth_token and ct0 are identical (make sure you copied two different cookies)"
    if len(at) >= 100 and len(c0) <= 50:
        return "auth_token looks much longer than ct0 — you may have pasted them swapped"
    if len(at) < 20 or len(c0) < 20:
        return "one of the cookie values looks truncated (too short)"
    if any(ch.isspace() for ch in at) or any(ch.isspace() for ch in c0):
        return "cookie contains whitespace (copy only the Value column, not the whole row)"
    return ""


def parse_timestamp(ts: str) -> float:
    """Parse ISO-8601 or X RFC-2822 timestamp string into POSIX seconds (0.0 on failure)."""
    s = (ts or "").strip()
    if not s:
        return 0.0
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.timestamp()
    except ValueError:
        pass
    try:
        dt2 = parsedate_to_datetime(s)
        if dt2.tzinfo is None:
            dt2 = dt2.replace(tzinfo=timezone.utc)
        return dt2.timestamp()
    except (TypeError, ValueError):
        return 0.0


def is_safe_pbs_image_url(url: str) -> bool:
    """Return True strictly for https://pbs.twimg.com/... image URLs."""
    if not url:
        return False
    parsed = urllib.parse.urlsplit(url.strip())
    host = (parsed.hostname or "").lower()
    return parsed.scheme == "https" and host in ALLOWED_IMAGE_HOSTS and bool(parsed.path and parsed.path != "/")


@dataclass(frozen=True)
class MediaItem:
    kind: str  # "image", "video", "gif", "link"
    url: str
    duration: str = ""
    alt_text: str = ""
    image_url: str = ""
    ocr_text: str = ""
    ocr_checked: bool = False

    def label(self) -> str:
        if self.duration:
            return f"[{self.kind} {self.duration}]"
        return f"[{self.kind}]"

    def ocr_source_url(self) -> str:
        if self.kind != "image":
            return ""
        if is_safe_pbs_image_url(self.image_url):
            return self.image_url.strip()
        if is_safe_pbs_image_url(self.url):
            return self.url.strip()
        return ""

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {"kind": self.kind, "url": self.url}
        if self.duration:
            d["duration"] = self.duration
        if self.alt_text:
            d["alt_text"] = self.alt_text
        if self.image_url:
            d["image_url"] = self.image_url
        if self.ocr_text:
            d["ocr_text"] = self.ocr_text
        if self.ocr_checked:
            d["ocr_checked"] = True
        return d

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> MediaItem:
        kind = sanitize_text(str(data.get("kind", "link")), allow_newlines=False).strip() or "link"
        url = sanitize_text(str(data.get("url", "")), allow_newlines=False).strip()
        raw_img = sanitize_text(
            str(data.get("image_url") or data.get("media_url_https") or ""),
            allow_newlines=False,
        ).strip()
        if not raw_img and kind == "image" and is_safe_pbs_image_url(url):
            raw_img = url
        ocr_text = sanitize_text(str(data.get("ocr_text", "")), allow_newlines=True).strip()
        ocr_checked = bool(data.get("ocr_checked", False)) or bool(ocr_text)
        return cls(
            kind=kind,
            url=url or raw_img,
            duration=sanitize_text(str(data.get("duration", "")), allow_newlines=False).strip(),
            alt_text=sanitize_text(str(data.get("alt_text", "")), allow_newlines=True).strip(),
            image_url=raw_img,
            ocr_text=ocr_text,
            ocr_checked=ocr_checked,
        )


@dataclass(frozen=True)
class QuotePost:
    author_name: str
    author_handle: str
    created_at: str
    text: str
    url: str = ""
    media: tuple[MediaItem, ...] = ()
    id: str = ""
    reply_to_id: str = ""
    depth: int = 0
    quote: QuotePost | None = None
    quoted_status_id: str = ""

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "author_name": self.author_name,
            "author_handle": self.author_handle,
            "created_at": self.created_at,
            "text": self.text,
            "url": self.url,
        }
        if self.media:
            d["media"] = [m.to_dict() for m in self.media]
        if self.id:
            d["id"] = self.id
        if self.reply_to_id:
            d["reply_to_id"] = self.reply_to_id
        if self.depth > 0:
            d["depth"] = self.depth
        if self.quote is not None:
            q_dict = self.quote.to_dict()
            q_dict.pop("quote", None)
            q_dict.pop("quoted_status_id", None)
            d["quote"] = q_dict
        if self.quoted_status_id:
            d["quoted_status_id"] = self.quoted_status_id
        return d

    @classmethod
    def from_dict(cls, data: dict[str, Any], *, _quote_depth: int = 1) -> QuotePost:
        raw_name = sanitize_text(str(data.get("author_name", "")), allow_newlines=False).strip()
        try:
            depth = max(0, int(data.get("depth") or 0))
        except (TypeError, ValueError):
            depth = 0
        media_raw = data.get("media") or []
        media = tuple(
            MediaItem.from_dict(m) for m in media_raw if isinstance(m, dict) and (m.get("url") or m.get("image_url"))
        )
        nested_quote: QuotePost | None = None
        if _quote_depth < 2:
            q_raw = data.get("quote")
            if _has_quote_content(q_raw):
                nested_quote = cls.from_dict(q_raw, _quote_depth=_quote_depth + 1)
        q_sid = sanitize_text(str(data.get("quoted_status_id", "")), allow_newlines=False).strip()
        if nested_quote is not None and nested_quote.id and not q_sid:
            q_sid = nested_quote.id
        return cls(
            author_name=raw_name,
            author_handle=sanitize_text(str(data.get("author_handle", "")), allow_newlines=False).lstrip("@").strip(),
            created_at=sanitize_text(str(data.get("created_at", "")), allow_newlines=False).strip(),
            text=sanitize_text(str(data.get("text", "")), allow_newlines=True).strip(),
            url=sanitize_text(str(data.get("url", "")), allow_newlines=False).strip(),
            media=media,
            id=sanitize_text(str(data.get("id", "")), allow_newlines=False).strip(),
            reply_to_id=sanitize_text(str(data.get("reply_to_id", "")), allow_newlines=False).strip(),
            depth=depth,
            quote=nested_quote,
            quoted_status_id=q_sid if _quote_depth < 2 else "",
        )


@dataclass(frozen=True)
class ThreadStep:
    id: str
    created_at: str = ""
    text: str = ""
    url: str = ""
    media: tuple[MediaItem, ...] = ()
    quote: QuotePost | None = None

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {"id": self.id}
        if self.created_at:
            d["created_at"] = self.created_at
        if self.text:
            d["text"] = self.text
        if self.url:
            d["url"] = self.url
        if self.media:
            d["media"] = [m.to_dict() for m in self.media]
        if self.quote is not None:
            d["quote"] = self.quote.to_dict()
        return d

    @classmethod
    def from_dict(cls, data: dict[str, Any], *, fallback_handle: str = "") -> ThreadStep:
        sid = sanitize_text(str(data.get("id", "")), allow_newlines=False).strip()
        url = sanitize_text(str(data.get("url", "")), allow_newlines=False).strip()
        if not url and sid and sid.isdigit():
            url = (
                f"https://x.com/{fallback_handle}/status/{sid}"
                if fallback_handle
                else f"https://x.com/i/status/{sid}"
            )
        media_raw = data.get("media") or []
        media = tuple(
            MediaItem.from_dict(m)
            for m in media_raw
            if isinstance(m, dict) and (m.get("url") or m.get("image_url") or m.get("media_url_https"))
        )
        q_raw = data.get("quote")
        quote = QuotePost.from_dict(q_raw) if _has_quote_content(q_raw) else None
        return cls(
            id=sid,
            created_at=sanitize_text(str(data.get("created_at", "")), allow_newlines=False).strip(),
            text=sanitize_text(str(data.get("text", "")), allow_newlines=True).strip(),
            url=url,
            media=media,
            quote=quote,
        )


@dataclass(frozen=True)
class ThreadContext:
    parents: list[QuotePost] = field(default_factory=list)
    steps: list[ThreadStep] = field(default_factory=list)
    comments: list[QuotePost] = field(default_factory=list)
    focal_quote: QuotePost | None = None
    found_focal: bool = False


def _has_quote_content(raw: Any) -> bool:
    return isinstance(raw, dict) and bool(raw.get("text") or raw.get("media") or raw.get("quote"))


@dataclass
class Post:
    id: str
    author_name: str
    author_handle: str
    created_at: str
    text: str
    url: str
    feed: str = "for_you"
    media: list[MediaItem] = field(default_factory=list)
    quote: QuotePost | None = None
    reposted_by_name: str = ""
    reposted_by_handle: str = ""
    reposted_at: str = ""
    reply_to_handle: str = ""
    is_thread: bool = False
    has_replies: bool = False
    thread_expanded: bool = False
    parent_posts: list[QuotePost] = field(default_factory=list)
    thread_steps: list[ThreadStep] = field(default_factory=list)
    comments: list[QuotePost] = field(default_factory=list)

    def __post_init__(self) -> None:
        if self.thread_steps:
            self.is_thread = True

    def step_ids(self) -> list[str]:
        """Return deduplicated non-root tweet IDs across `thread_steps`."""
        out: list[str] = []
        seen: set[str] = {self.id}
        for st in self.thread_steps:
            if st.id and ":part:" not in st.id and st.id not in seen:
                seen.add(st.id)
                out.append(st.id)
        return out

    def sort_timestamp(self) -> float:
        ts = self.reposted_at or self.created_at
        return parse_timestamp(ts)

    def root_media(self) -> list[MediaItem]:
        """Return media attached strictly to the root post."""
        return list(self.media)

    def all_media_items(self, *, include_comments: bool = False) -> list[MediaItem]:
        """Return deduplicated media across root post, thread steps, quotes, parents, and optionally replies."""
        out: list[MediaItem] = []
        seen: set[tuple[str, str]] = set()

        def _collect_from_quote(qp: QuotePost | None) -> None:
            if qp is None:
                return
            for qm in qp.media:
                key = (qm.kind, qm.image_url or qm.url)
                if key not in seen:
                    seen.add(key)
                    out.append(qm)
            if qp.quote is not None:
                _collect_from_quote(qp.quote)

        for m in self.root_media():
            key = (m.kind, m.image_url or m.url)
            if key not in seen:
                seen.add(key)
                out.append(m)
        _collect_from_quote(self.quote)
        for st in self.thread_steps:
            for sm in st.media:
                key = (sm.kind, sm.image_url or sm.url)
                if key not in seen:
                    seen.add(key)
                    out.append(sm)
            _collect_from_quote(st.quote)
        for pp in self.parent_posts:
            _collect_from_quote(pp)
        if include_comments:
            for cm in self.comments:
                _collect_from_quote(cm)
        return out

    def full_body_text(self, *, include_thread: bool = True) -> str:
        if include_thread and self.thread_steps:
            chunks = [self.text.strip()]
            for st in self.thread_steps:
                if st.text.strip():
                    chunks.append(st.text.strip())
            return "\n\n".join(c for c in chunks if c)
        return self.text.strip()

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "id": self.id,
            "author_name": self.author_name,
            "author_handle": self.author_handle,
            "created_at": self.created_at,
            "text": self.text,
            "url": self.url,
            "feed": self.feed,
        }
        if self.media:
            d["media"] = [m.to_dict() for m in self.media]
        if self.quote is not None:
            d["quote"] = self.quote.to_dict()
        if self.reposted_by_handle:
            d["reposted_by_name"] = self.reposted_by_name
            d["reposted_by_handle"] = self.reposted_by_handle
            if self.reposted_at:
                d["reposted_at"] = self.reposted_at
        if self.reply_to_handle:
            d["reply_to_handle"] = self.reply_to_handle
        if self.is_thread:
            d["is_thread"] = True
        if self.has_replies:
            d["has_replies"] = True
        if self.thread_expanded:
            d["thread_expanded"] = True
        if self.parent_posts:
            d["parent_posts"] = [p.to_dict() for p in self.parent_posts]
        if self.thread_steps:
            d["thread_steps"] = [st.to_dict() for st in self.thread_steps]
        if self.comments:
            d["comments"] = [c.to_dict() for c in self.comments]
        return d

    def to_json(self) -> str:
        return (
            json.dumps(self.to_dict(), ensure_ascii=False)
            .replace("\u2028", "\\u2028")
            .replace("\u2029", "\\u2029")
            .replace("\x85", "\\u0085")
        )

    @classmethod
    def from_dict(cls, data: dict[str, Any], default_feed: str = "for_you") -> Post:
        if not isinstance(data, dict):
            raise ValueError("post entry must be a JSON object")
        post_id = sanitize_text(str(data.get("id") or data.get("rest_id") or ""), allow_newlines=False).strip()
        if not post_id:
            raise ValueError("post missing required 'id'")
        handle = sanitize_text(
            str(data.get("author_handle") or data.get("author") or data.get("handle") or ""),
            allow_newlines=False,
        ).lstrip("@").strip()
        name = sanitize_text(str(data.get("author_name", "")), allow_newlines=False).strip() or handle or "unknown"
        url = sanitize_text(str(data.get("url", "")), allow_newlines=False).strip()
        if not url:
            url = f"https://x.com/{handle}/status/{post_id}" if handle else f"https://x.com/i/status/{post_id}"
        feed = sanitize_text(str(data.get("feed", default_feed)), allow_newlines=False).strip() or default_feed
        if feed not in FEEDS:
            feed = default_feed if default_feed in FEEDS else "for_you"

        media_raw = data.get("media") or []
        media = [
            MediaItem.from_dict(m)
            for m in media_raw
            if isinstance(m, dict)
            and not m.get("from_thread")
            and (m.get("url") or m.get("image_url") or m.get("media_url_https"))
        ]

        quote_raw = data.get("quote")
        quote = QuotePost.from_dict(quote_raw) if _has_quote_content(quote_raw) else None
        parents_raw = data.get("parent_posts") or []
        parent_posts = [QuotePost.from_dict(p) for p in parents_raw if _has_quote_content(p)]

        steps_raw = data.get("thread_steps") or []
        thread_steps = [
            ThreadStep.from_dict(st, fallback_handle=handle)
            for st in steps_raw
            if isinstance(st, dict) and (st.get("id") or st.get("text") or st.get("media") or st.get("quote"))
        ]
        if not thread_steps:
            parts = [
                cleaned.strip()
                for p in (data.get("thread_parts") or [])
                if (cleaned := sanitize_text(str(p), allow_newlines=True)).strip()
            ]
            tids = [
                cleaned
                for t in (data.get("thread_ids") or [])
                if (cleaned := sanitize_text(str(t), allow_newlines=False).strip())
            ]
            for idx, part_txt in enumerate(parts):
                sid = tids[idx] if idx < len(tids) else ""
                s_url = (
                    f"https://x.com/{handle}/status/{sid}"
                    if (handle and sid.isdigit())
                    else (f"https://x.com/i/status/{sid}" if sid.isdigit() else "")
                )
                thread_steps.append(ThreadStep(id=sid, text=part_txt, url=s_url))

        comments_raw = data.get("comments") or []
        comments = [QuotePost.from_dict(c) for c in comments_raw if _has_quote_content(c)]
        reply_to_handle = sanitize_text(str(data.get("reply_to_handle", "")), allow_newlines=False).lstrip("@").strip()
        if reply_to_handle and handle and reply_to_handle.lower() == handle.lower():
            reply_to_handle = ""

        created_raw = sanitize_text(str(data.get("created_at", "")), allow_newlines=False).strip()
        reposted_at_raw = sanitize_text(str(data.get("reposted_at", "")), allow_newlines=False).strip()

        return cls(
            id=post_id,
            author_name=name,
            author_handle=handle,
            created_at=_parse_x_created_at(created_raw) if created_raw else "",
            text=sanitize_text(str(data.get("text", "")), allow_newlines=True),
            url=url,
            feed=feed,
            media=media,
            quote=quote,
            reposted_by_name=sanitize_text(str(data.get("reposted_by_name", "")), allow_newlines=False).strip(),
            reposted_by_handle=sanitize_text(str(data.get("reposted_by_handle", "")), allow_newlines=False).lstrip("@").strip(),
            reposted_at=_parse_x_created_at(reposted_at_raw) if reposted_at_raw else "",
            reply_to_handle=reply_to_handle,
            is_thread=bool(data.get("is_thread", False)) or bool(thread_steps),
            has_replies=bool(data.get("has_replies", False)),
            thread_expanded=bool(data.get("thread_expanded", False)),
            parent_posts=parent_posts,
            thread_steps=thread_steps,
            comments=comments,
        )


def _media_identity_key(m: MediaItem) -> tuple[str, str]:
    return (m.kind, m.image_url or m.url)


def _merge_media_item(base: MediaItem, incoming: MediaItem) -> MediaItem:
    ocr_txt = incoming.ocr_text or base.ocr_text
    ocr_chk = incoming.ocr_checked or base.ocr_checked or bool(ocr_txt)
    return MediaItem(
        kind=base.kind or incoming.kind,
        url=base.url or incoming.url,
        duration=base.duration or incoming.duration,
        alt_text=base.alt_text or incoming.alt_text,
        image_url=base.image_url or incoming.image_url,
        ocr_text=ocr_txt,
        ocr_checked=ocr_chk,
    )


def _merge_media_list(base_media: Iterable[MediaItem], inc_media: Iterable[MediaItem]) -> list[MediaItem]:
    base_list = list(base_media)
    inc_list = list(inc_media)
    inc_by_key = {_media_identity_key(m): m for m in inc_list}
    inc_by_url = {(m.kind, m.url): m for m in inc_list}
    merged: list[MediaItem] = []
    seen_keys: set[tuple[str, str]] = set()
    seen_urls: set[tuple[str, str]] = set()

    for m in base_list:
        k = _media_identity_key(m)
        uk = (m.kind, m.url)
        other = inc_by_key.get(k) or inc_by_url.get(uk)
        item = _merge_media_item(m, other) if other is not None else m
        merged.append(item)
        seen_keys.add(_media_identity_key(item))
        seen_urls.add((item.kind, item.url))

    for m in inc_list:
        k = _media_identity_key(m)
        uk = (m.kind, m.url)
        if k not in seen_keys and uk not in seen_urls:
            merged.append(m)
            seen_keys.add(k)
            seen_urls.add(uk)
    return merged


def _merge_quote(
    base: QuotePost | None,
    incoming: QuotePost | None,
    *,
    _depth: int = 1,
) -> QuotePost | None:
    if base is None:
        return incoming
    if incoming is None:
        return base
    best_text = incoming.text if len(incoming.text) > len(base.text) else base.text
    merged_media = tuple(_merge_media_list(base.media, incoming.media))
    nested = (
        _merge_quote(base.quote, incoming.quote, _depth=_depth + 1)
        if _depth < 2
        else None
    )
    return QuotePost(
        author_name=base.author_name or incoming.author_name,
        author_handle=base.author_handle or incoming.author_handle,
        created_at=base.created_at or incoming.created_at,
        text=best_text,
        url=base.url or incoming.url,
        media=merged_media,
        id=base.id or incoming.id,
        reply_to_id=base.reply_to_id or incoming.reply_to_id,
        depth=base.depth or incoming.depth,
        quote=nested,
        quoted_status_id=(base.quoted_status_id or incoming.quoted_status_id) if _depth < 2 else "",
    )


def _merge_thread_steps(
    base_steps: list[ThreadStep],
    inc_steps: list[ThreadStep],
    *,
    prefer_incoming: bool = False,
) -> list[ThreadStep]:
    if not base_steps:
        return list(inc_steps)
    if not inc_steps:
        return list(base_steps)

    base_by_id = {st.id: st for st in base_steps if st.id}
    inc_by_id = {st.id: st for st in inc_steps if st.id}

    def _merge_one(a: ThreadStep, b: ThreadStep) -> ThreadStep:
        txt = b.text if (prefer_incoming and b.text) or len(b.text) > len(a.text) else a.text
        return ThreadStep(
            id=a.id or b.id,
            created_at=a.created_at or b.created_at,
            text=txt,
            url=a.url or b.url,
            media=tuple(_merge_media_list(a.media, b.media)),
            quote=_merge_quote(a.quote, b.quote),
        )

    if prefer_incoming or len(inc_steps) >= len(base_steps):
        primary, secondary_map = inc_steps, base_by_id
        merged = [
            _merge_one(secondary_map[st.id], st) if st.id in secondary_map else st
            for st in primary
        ]
        if not prefer_incoming:
            seen_ids = {st.id for st in merged if st.id}
            for st in base_steps:
                if st.id and st.id not in seen_ids:
                    merged.append(st)
                    seen_ids.add(st.id)
        return merged

    merged_keep = [
        _merge_one(st, inc_by_id[st.id]) if st.id in inc_by_id else st
        for st in base_steps
    ]
    seen_ids = {st.id for st in merged_keep if st.id}
    for st in inc_steps:
        if st.id and st.id not in seen_ids:
            merged_keep.append(st)
            seen_ids.add(st.id)
    return merged_keep


def _merge_comments(
    base_comments: list[QuotePost],
    inc_comments: list[QuotePost],
    *,
    prefer_incoming: bool,
) -> list[QuotePost]:
    if not base_comments:
        return list(inc_comments)
    if not inc_comments:
        return list(base_comments)
    if prefer_incoming or len(inc_comments) > len(base_comments):
        base_by_id = {c.id: c for c in base_comments if c.id}
        out: list[QuotePost] = []
        for inc_c in inc_comments:
            prev = base_by_id.get(inc_c.id) if inc_c.id else None
            if prev is not None:
                out.append(
                    QuotePost(
                        author_name=inc_c.author_name or prev.author_name,
                        author_handle=inc_c.author_handle or prev.author_handle,
                        created_at=inc_c.created_at or prev.created_at,
                        text=inc_c.text or prev.text,
                        url=inc_c.url or prev.url,
                        media=tuple(_merge_media_list(prev.media, inc_c.media)),
                        id=inc_c.id,
                        reply_to_id=inc_c.reply_to_id or prev.reply_to_id,
                        depth=inc_c.depth,
                        quote=_merge_quote(prev.quote, inc_c.quote),
                        quoted_status_id=inc_c.quoted_status_id or prev.quoted_status_id,
                    )
                )
            else:
                out.append(inc_c)
        return out
    return list(base_comments)


def _merge_parent_posts(
    base_parents: list[QuotePost],
    inc_parents: list[QuotePost],
    *,
    prefer_incoming: bool = False,
) -> list[QuotePost]:
    if not base_parents:
        return list(inc_parents)
    if not inc_parents:
        return list(base_parents)
    if prefer_incoming or len(inc_parents) > len(base_parents):
        base_by_id = {p.id: p for p in base_parents if p.id}
        return [_merge_quote(base_by_id.get(p.id), p) or p for p in inc_parents]
    inc_by_id = {p.id: p for p in inc_parents if p.id}
    return [_merge_quote(p, inc_by_id.get(p.id)) or p for p in base_parents]


def merge_post_data(
    base: Post,
    incoming: Post,
    *,
    prefer_incoming_hydrated: bool = False,
) -> Post:
    """Union two copies of the same post without losing hydrated parents, threads, replies, or OCR."""
    merged_media = _merge_media_list(base.media, incoming.media)
    parent_posts = _merge_parent_posts(
        base.parent_posts,
        incoming.parent_posts,
        prefer_incoming=prefer_incoming_hydrated and bool(incoming.parent_posts),
    )

    merged_steps = _merge_thread_steps(
        base.thread_steps,
        incoming.thread_steps,
        prefer_incoming=prefer_incoming_hydrated and bool(incoming.thread_steps),
    )
    comments = _merge_comments(
        base.comments,
        incoming.comments,
        prefer_incoming=prefer_incoming_hydrated,
    )

    return Post(
        id=base.id,
        author_name=base.author_name or incoming.author_name,
        author_handle=base.author_handle or incoming.author_handle,
        created_at=base.created_at or incoming.created_at,
        text=base.text if len(base.text) >= len(incoming.text) else incoming.text,
        url=base.url or incoming.url,
        feed=base.feed,
        media=merged_media,
        quote=_merge_quote(base.quote, incoming.quote),
        reposted_by_name=base.reposted_by_name or incoming.reposted_by_name,
        reposted_by_handle=base.reposted_by_handle or incoming.reposted_by_handle,
        reposted_at=base.reposted_at or incoming.reposted_at,
        reply_to_handle=base.reply_to_handle or incoming.reply_to_handle,
        is_thread=base.is_thread or incoming.is_thread or bool(merged_steps),
        has_replies=bool(comments) or (base.has_replies or incoming.has_replies),
        thread_expanded=base.thread_expanded or incoming.thread_expanded,
        parent_posts=parent_posts,
        thread_steps=merged_steps,
        comments=comments,
    )


def apply_ocr_map_to_post(
    post: Post,
    ocr_updates: dict[str, tuple[str, bool]],
) -> tuple[Post, bool]:
    """Non-destructively merge `{image_url: (ocr_text, ocr_checked)}` onto matching media across `post`."""
    if not ocr_updates:
        return post, False
    changed = False

    def _patch_media_seq(items: Iterable[MediaItem]) -> list[MediaItem]:
        nonlocal changed
        out: list[MediaItem] = []
        for m in items:
            src = m.ocr_source_url()
            hit = ocr_updates.get(src) or ocr_updates.get(m.image_url) or ocr_updates.get(m.url)
            if hit is not None:
                new_txt = sanitize_text(hit[0], allow_newlines=True).strip()
                new_chk = bool(hit[1]) or bool(new_txt)
                if new_txt != m.ocr_text or new_chk != m.ocr_checked:
                    changed = True
                    out.append(
                        MediaItem(
                            kind=m.kind,
                            url=m.url,
                            duration=m.duration,
                            alt_text=m.alt_text,
                            image_url=m.image_url or src,
                            ocr_text=new_txt,
                            ocr_checked=new_chk,
                        )
                    )
                    continue
            out.append(m)
        return out

    def _patch_quote(qp: QuotePost | None, depth: int = 1) -> QuotePost | None:
        if qp is None:
            return None
        new_m = tuple(_patch_media_seq(qp.media))
        new_nested = _patch_quote(qp.quote, depth + 1) if depth < 2 else None
        if new_m == qp.media and new_nested == qp.quote:
            return qp
        return QuotePost(
            author_name=qp.author_name,
            author_handle=qp.author_handle,
            created_at=qp.created_at,
            text=qp.text,
            url=qp.url,
            media=new_m,
            id=qp.id,
            reply_to_id=qp.reply_to_id,
            depth=qp.depth,
            quote=new_nested,
            quoted_status_id=qp.quoted_status_id,
        )

    new_media = _patch_media_seq(post.media)
    new_quote = _patch_quote(post.quote)
    new_parents = [_patch_quote(p) or p for p in post.parent_posts]
    new_steps = [
        ThreadStep(
            id=st.id,
            created_at=st.created_at,
            text=st.text,
            url=st.url,
            media=tuple(_patch_media_seq(st.media)),
            quote=_patch_quote(st.quote),
        )
        for st in post.thread_steps
    ]
    new_comments = [_patch_quote(c) or c for c in post.comments]

    if not changed:
        return post, False

    updated = Post(
        id=post.id,
        author_name=post.author_name,
        author_handle=post.author_handle,
        created_at=post.created_at,
        text=post.text,
        url=post.url,
        feed=post.feed,
        media=new_media,
        quote=new_quote,
        reposted_by_name=post.reposted_by_name,
        reposted_by_handle=post.reposted_by_handle,
        reposted_at=post.reposted_at,
        reply_to_handle=post.reply_to_handle,
        is_thread=post.is_thread,
        has_replies=post.has_replies,
        thread_expanded=post.thread_expanded,
        parent_posts=new_parents,
        thread_steps=new_steps,
        comments=new_comments,
    )
    return updated, True


# ---------------------------------------------------------------------------
# DevTools "Copy as cURL (bash)" tokenizer & parser
# ---------------------------------------------------------------------------

_ANSI_C_ESCAPES: dict[str, str] = {
    "a": "\a",
    "b": "\b",
    "e": "\x1b",
    "E": "\x1b",
    "f": "\f",
    "n": "\n",
    "r": "\r",
    "t": "\t",
    "v": "\v",
    "\\": "\\",
    "'": "'",
    '"': '"',
    "?": "?",
}


def _tokenize_bash_curl(raw: str) -> list[str]:
    """Tokenize a POSIX/Bash cURL command, handling `'...'`, `"..."`, `$'...'`, and `\\\n`."""
    s = raw.replace("\r\n", "\n").replace("\r", "\n").strip()
    if not s:
        raise ValueError("empty cURL input")
    if re.search(r"\^\s*\n", s) or 'curl ^"' in s.lower() or " -H ^" in s:
        raise ValueError(
            "Windows cmd.exe cURL format (^ escapes) detected — choose 'Copy as cURL (bash)' in DevTools"
        )

    tokens: list[str] = []
    buf: list[str] = []
    in_token = False
    i = 0
    n = len(s)

    while i < n:
        ch = s[i]
        if ch in (" ", "\t", "\n"):
            if in_token:
                tokens.append("".join(buf))
                buf.clear()
                in_token = False
            i += 1
            continue

        if ch == "\\" and i + 1 < n and s[i + 1] == "\n":
            i += 2
            continue

        if ch == "#" and not in_token:
            nl = s.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue

        in_token = True
        if ch == "'":
            end = s.find("'", i + 1)
            if end == -1:
                raise ValueError("unterminated single-quoted string in cURL command")
            buf.append(s[i + 1 : end])
            i = end + 1
        elif ch == "$" and i + 1 < n and s[i + 1] == "'":
            i += 2
            closed = False
            while i < n:
                c = s[i]
                if c == "'":
                    i += 1
                    closed = True
                    break
                if c != "\\":
                    buf.append(c)
                    i += 1
                    continue
                i += 1
                if i >= n:
                    raise ValueError("unterminated escape inside $'...' cURL token")
                esc = s[i]
                i += 1
                if esc in _ANSI_C_ESCAPES:
                    buf.append(_ANSI_C_ESCAPES[esc])
                elif esc == "x":
                    hex_part = s[i : i + 2]
                    m = re.match(r"^[0-9A-Fa-f]{1,2}", hex_part)
                    if m:
                        buf.append(chr(int(m.group(0), 16)))
                        i += len(m.group(0))
                    else:
                        buf.append("\\x")
                elif esc in ("u", "U"):
                    width = 4 if esc == "u" else 8
                    m = re.match(rf"^[0-9A-Fa-f]{{1,{width}}}", s[i : i + width])
                    if m:
                        buf.append(chr(int(m.group(0), 16)))
                        i += len(m.group(0))
                    else:
                        buf.append("\\" + esc)
                elif esc in "01234567":
                    oct_digits = esc
                    while len(oct_digits) < 3 and i < n and s[i] in "01234567":
                        oct_digits += s[i]
                        i += 1
                    buf.append(chr(int(oct_digits, 8)))
                else:
                    buf.append("\\" + esc)
            if not closed:
                raise ValueError("unterminated $'...' string in cURL command")
        elif ch == '"':
            i += 1
            closed = False
            while i < n:
                c = s[i]
                if c == '"':
                    i += 1
                    closed = True
                    break
                if c == "\\" and i + 1 < n:
                    nxt = s[i + 1]
                    if nxt == "\n":
                        i += 2
                        continue
                    if nxt in ('"', "\\", "$", "`"):
                        buf.append(nxt)
                        i += 2
                        continue
                buf.append(c)
                i += 1
            if not closed:
                raise ValueError("unterminated double-quoted string in cURL command")
        elif ch == "\\":
            if i + 1 >= n:
                raise ValueError("trailing backslash in cURL command")
            buf.append(s[i + 1])
            i += 2
        else:
            buf.append(ch)
            i += 1

    if in_token:
        tokens.append("".join(buf))
    return tokens


def _parse_cookie_jar_string(cookie_header: str) -> dict[str, str]:
    jar: dict[str, str] = {}
    for chunk in cookie_header.split(";"):
        part = chunk.strip(" \t")
        if "=" not in part:
            continue
        k, v = part.split("=", 1)
        key = k.strip(" \t")
        val = v.strip(" \t").strip('"').strip("'")
        if key and val:
            jar[key] = val
    return jar


def _extract_bool_features(raw_obj: Any) -> dict[str, bool]:
    if isinstance(raw_obj, str):
        try:
            raw_obj = json.loads(raw_obj)
        except ValueError:
            return {}
    if not isinstance(raw_obj, dict):
        return {}
    return {
        k: v
        for k, v in raw_obj.items()
        if isinstance(k, str) and re.fullmatch(r"[A-Za-z0-9_]+", k) and isinstance(v, bool)
    }


def parse_curl_command(raw: str) -> CurlCapture:
    """Parse a browser DevTools 'Copy as cURL (bash)' string into cookies & GraphQL overrides."""
    tokens = _tokenize_bash_curl(raw)
    if not tokens:
        raise ValueError("empty cURL command")

    idx = 0
    first_base = tokens[0].rsplit("/", 1)[-1].lower()
    if first_base in ("curl", "curl.exe"):
        idx = 1

    urls: list[str] = []
    headers: list[tuple[str, str]] = []
    cookie_blobs: list[str] = []
    body_blobs: list[str] = []
    ua_override = ""

    opts_with_arg = {
        "-X", "--request", "-o", "--output", "--connect-timeout", "-m", "--max-time",
        "-x", "--proxy", "-u", "--user", "-e", "--referer", "--resolve",
    }

    def _take_opt(tok: str, shorts: tuple[str, ...], longs: tuple[str, ...]) -> tuple[bool, str | None]:
        if tok in shorts or tok in longs:
            return (True, tokens[idx]) if idx < len(tokens) else (False, None)
        for s in shorts:
            if tok.startswith(s) and len(tok) > len(s):
                return False, tok[len(s) :]
        for lg in longs:
            if tok.startswith(lg + "="):
                return False, tok[len(lg) + 1 :]
        return False, None

    data_longs = ("--data", "--data-raw", "--data-binary", "--data-ascii")
    while idx < len(tokens):
        tok = tokens[idx]
        idx += 1
        if (m := _take_opt(tok, ("-H",), ("--header",)))[1] is not None:
            idx += int(m[0])
            if ":" in m[1]:
                hk, hv = m[1].split(":", 1)
                headers.append((hk.strip().lower(), hv.strip(" \t")))
        elif (m := _take_opt(tok, ("-b",), ("--cookie",)))[1] is not None:
            idx += int(m[0])
            cookie_blobs.append(m[1])
        elif (m := _take_opt(tok, ("-A",), ("--user-agent",)))[1] is not None:
            idx += int(m[0])
            ua_override = m[1].strip(" \t")
        elif (m := _take_opt(tok, ("-d",), data_longs))[1] is not None:
            idx += int(m[0])
            body_blobs.append(m[1])
        elif (m := _take_opt(tok, (), ("--url",)))[1] is not None:
            idx += int(m[0])
            urls.append(m[1])
        elif tok in opts_with_arg and idx < len(tokens):
            idx += 1
        elif tok.startswith("-"):
            continue
        elif tok.startswith(("http://", "https://")):
            urls.append(tok)

    if not urls:
        raise ValueError("cURL command does not contain a target https://x.com URL")

    target_url = urls[0].strip()
    parsed_url = urllib.parse.urlsplit(target_url)
    host = (parsed_url.hostname or "").lower()
    if parsed_url.scheme != "https" or host not in ALLOWED_CURL_HOSTS:
        raise ValueError(
            f"cURL URL must target https://x.com (or twitter.com), got {parsed_url.scheme}://{host or '?'}"
        )

    cookies: dict[str, str] = {}
    csrf_header = ""
    bearer_token = ""
    user_agent = ua_override

    for hk, hv in headers:
        if hk == "cookie":
            cookies.update(_parse_cookie_jar_string(hv))
        elif hk == "x-csrf-token" and hv:
            csrf_header = validate_header_value(hv, "ct0")
        elif hk == "user-agent" and hv and not user_agent:
            user_agent = validate_header_value(hv, "user_agent")
        elif hk == "authorization" and hv.lower().startswith("bearer "):
            cand_b = validate_header_value(hv[7:], "bearer_token")
            if cand_b:
                bearer_token = cand_b

    if user_agent:
        user_agent = validate_header_value(user_agent, "user_agent")

    for blob in cookie_blobs:
        cookies.update(_parse_cookie_jar_string(blob))

    auth_token = clean_cookie_value(cookies.get("auth_token", ""), "auth_token")
    ct0 = clean_cookie_value(cookies.get("ct0", "") or csrf_header, "ct0")
    if not auth_token or not ct0:
        raise ValueError(
            "cURL command is missing 'auth_token' or 'ct0' cookies (copy a logged-in HomeTimeline or TweetDetail request)"
        )

    query_ids: dict[str, str] = {}
    features: dict[str, bool] = {}

    m_path = _GRAPHQL_PATH_RE.search(parsed_url.path)
    op_from_path = ""
    if m_path:
        qid_cand, op_cand = m_path.group(1), m_path.group(2)
        if op_cand in VALID_OPERATIONS and is_valid_query_id(qid_cand):
            query_ids[op_cand] = qid_cand
            op_from_path = op_cand

    qs = urllib.parse.parse_qs(parsed_url.query)
    if "features" in qs and qs["features"]:
        features.update(_extract_bool_features(qs["features"][0]))

    for body in body_blobs:
        try:
            b_obj = json.loads(body)
        except ValueError:
            continue
        if isinstance(b_obj, dict):
            if "features" in b_obj:
                features.update(_extract_bool_features(b_obj["features"]))
            b_qid = b_obj.get("queryId")
            b_op = b_obj.get("operationName") or op_from_path
            if b_op in VALID_OPERATIONS and is_valid_query_id(b_qid):
                query_ids[str(b_op)] = str(b_qid).strip()

    return CurlCapture(
        auth_token=auth_token,
        ct0=ct0,
        user_agent=user_agent,
        bearer_token=bearer_token,
        query_ids=query_ids,
        features=features,
    )


# ---------------------------------------------------------------------------
# Unauthenticated pbs.twimg.com image fetch & local Tesseract OCR runner
# ---------------------------------------------------------------------------

class _NoRedirect(urllib.request.HTTPRedirectHandler):
    """Never follow 3xx redirects so Cookie / Authorization headers or host bounds cannot leak."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


_OPENER = urllib.request.build_opener(_NoRedirect)


def fetch_pbs_image_bytes(
    image_url: str,
    *,
    timeout: int = OCR_FETCH_TIMEOUT,
    max_bytes: int = MAX_OCR_IMAGE_BYTES,
    opener: urllib.request.OpenerDirector = _OPENER,
) -> bytes:
    """Download image bytes strictly from https://pbs.twimg.com with zero auth headers."""
    clean_url = (image_url or "").strip()
    if not is_safe_pbs_image_url(clean_url):
        raise OCRPermanentError(f"refusing non-pbs.twimg.com OCR image URL: {clean_url or '<empty>'}")

    req = urllib.request.Request(
        clean_url,
        headers={
            "User-Agent": DEFAULT_USER_AGENT,
            "Accept": "image/avif,image/webp,image/png,image/jpeg,image/*;q=0.8",
        },
        method="GET",
    )
    try:
        with opener.open(req, timeout=timeout) as resp:
            ctype_raw = resp.headers.get("Content-Type") if resp.headers else ""
            ctype = (ctype_raw or "").split(";", 1)[0].strip().lower()
            if not ctype.startswith("image/"):
                raise OCRPermanentError(f"unexpected non-image Content-Type: {ctype or 'missing'}")
            cl_hdr = resp.headers.get("Content-Length") if resp.headers else None
            if cl_hdr:
                try:
                    if int(cl_hdr) > max_bytes:
                        raise OCRPermanentError(f"image exceeds {max_bytes // (1024 * 1024)} MB cap")
                except ValueError:
                    pass
            chunks: list[bytes] = []
            total = 0
            while True:
                blk = resp.read(65536)
                if not blk:
                    break
                total += len(blk)
                if total > max_bytes:
                    raise OCRPermanentError(f"image exceeds {max_bytes // (1024 * 1024)} MB cap")
                chunks.append(blk)
            data = b"".join(chunks)
            if not data:
                raise OCRPermanentError("empty image response")
            return data
    except urllib.error.HTTPError as exc:
        try:
            if exc.code in (403, 404, 410):
                raise OCRPermanentError(f"image unavailable (HTTP {exc.code})") from exc
            if 300 <= exc.code < 400:
                raise OCRPermanentError(f"refused redirect on image fetch (HTTP {exc.code})") from exc
            if exc.code in (429, 500, 502, 503, 504):
                raise NetworkTransientError(f"temporary image server error (HTTP {exc.code})") from exc
            raise AdapterError(f"image download failed (HTTP {exc.code})") from exc
        finally:
            exc.close()
    except urllib.error.URLError as exc:
        raise NetworkTransientError(f"network error fetching image: {exc.reason}") from exc
    except (http.client.HTTPException, EOFError, ConnectionError, TimeoutError, ssl.SSLError) as exc:
        raise NetworkTransientError(f"image download interrupted ({type(exc).__name__})") from exc


def run_tesseract_bytes(
    image_bytes: bytes,
    *,
    timeout: int = OCR_TESSERACT_TIMEOUT,
    tesseract_bin: str | None = None,
) -> str:
    """Pipe raw image bytes through `tesseract stdin stdout --psm 6 -l eng` with OMP_THREAD_LIMIT=1."""
    if not image_bytes:
        raise OCRPermanentError("empty image payload")
    exe = tesseract_bin or shutil.which("tesseract")
    if not exe:
        raise AdapterError("tesseract not found (install package 'tesseract-ocr' to enable OCR)")

    env = dict(os.environ)
    env["OMP_THREAD_LIMIT"] = "1"
    try:
        res = subprocess.run(
            [exe, "stdin", "stdout", "--psm", "6", "-l", "eng", "quiet"],
            input=image_bytes,
            capture_output=True,
            timeout=timeout,
            env=env,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        raise AdapterError(f"tesseract timed out after {timeout}s") from exc
    except OSError as exc:
        raise AdapterError(f"failed to run tesseract: {exc}") from exc

    if res.returncode != 0:
        stderr_msg = sanitize_text(res.stderr.decode("utf-8", errors="replace"), allow_newlines=False).strip()[:160]
        low = stderr_msg.lower()
        if any(tok in low for tok in ("traineddata", "failed loading language", "error opening data file", "tessdata")):
            raise AdapterError(
                "tesseract missing English language data (install package 'tesseract-ocr-eng')"
                + (f": {stderr_msg}" if stderr_msg else "")
            )
        if any(tok in low for tok in ("cannot read", "pix", "leptonica", "unsupported", "corrupt", "format")):
            raise OCRPermanentError(f"unreadable image format ({stderr_msg or 'leptonica error'})")
        raise AdapterError(f"tesseract exited {res.returncode}" + (f": {stderr_msg}" if stderr_msg else ""))

    raw_out = res.stdout.decode("utf-8", errors="replace")
    cleaned = sanitize_text(raw_out, allow_newlines=True)
    lines = [ln.strip() for ln in cleaned.split("\n")]
    compact: list[str] = []
    for ln in lines:
        if not ln:
            if compact and compact[-1] != "":
                compact.append("")
        else:
            compact.append(ln)
    while compact and compact[-1] == "":
        compact.pop()
    return "\n".join(compact).strip()


def ocr_image_url(
    image_url: str,
    *,
    fetch_fn: Callable[[str], bytes] | None = None,
    tesseract_fn: Callable[[bytes], str] | None = None,
) -> str:
    """Download a `pbs.twimg.com` image and return sanitized OCR text."""
    downloader = fetch_fn or fetch_pbs_image_bytes
    runner = tesseract_fn or run_tesseract_bytes
    img_bytes = downloader(image_url)
    return runner(img_bytes)


# ---------------------------------------------------------------------------
# X GraphQL HTTP client & response parsers
# ---------------------------------------------------------------------------

@dataclass
class _ParsedTweet:
    post: Post
    author_uid: str
    reply_to_id: str
    reply_to_uid: str
    self_thread_id: str
    conversation_id: str
    quoted_status_id: str = ""
    favorite_count: int = 0


def _gunzip_if_needed(
    raw: bytes,
    encoding: str,
    *,
    max_bytes: int = MAX_GRAPHQL_JSON_BYTES,
) -> bytes:
    if (encoding or "").strip().lower() != "gzip":
        if len(raw) > max_bytes:
            raise AdapterError(
                f"X response exceeds {max(1, max_bytes // (1024 * 1024))} MiB cap"
            )
        return raw
    if not raw or raw == b"\x1f":
        raise NetworkTransientError("truncated gzip header from x.com")
    if raw[:2] != b"\x1f\x8b":
        raise AdapterError("invalid gzip response from x.com (missing gzip header)")
    try:
        with gzip.GzipFile(fileobj=io.BytesIO(raw)) as gz:
            out = gz.read(max_bytes + 1)
    except (EOFError, zlib.error, gzip.BadGzipFile) as exc:
        raise NetworkTransientError(
            f"truncated or corrupt gzip stream from x.com ({type(exc).__name__})"
        ) from exc
    if len(out) > max_bytes:
        raise AdapterError(
            f"decompressed X response exceeds {max(1, max_bytes // (1024 * 1024))} MiB cap"
        )
    return out


def _extract_graphql_errors(payload: Any) -> tuple[str, set[int]]:
    if not isinstance(payload, dict):
        return "", set()
    errs = payload.get("errors")
    if not isinstance(errs, list) or not errs:
        return "", set()
    msgs: list[str] = []
    codes: set[int] = set()
    for e in errs:
        if isinstance(e, dict):
            code = e.get("code")
            if isinstance(code, int) and not isinstance(code, bool):
                codes.add(code)
            if len(msgs) < 2:
                msg = sanitize_text(str(e.get("message") or ""), allow_newlines=False).strip()[:260]
                if msg and code is not None:
                    msgs.append(f"{msg} (code {code})")
                elif msg:
                    msgs.append(msg)
        elif isinstance(e, str) and e.strip() and len(msgs) < 2:
            msgs.append(sanitize_text(e, allow_newlines=False).strip()[:260])
    return "; ".join(m for m in msgs if m), codes


def _extract_graphql_error_messages(payload: Any) -> str:
    msg, _codes = _extract_graphql_errors(payload)
    return msg


def _has_operation_subtree(operation: str, payload: Any) -> bool:
    if not isinstance(payload, dict):
        return False
    data = payload.get("data")
    if not isinstance(data, dict) or not data:
        return False
    if operation in ("HomeTimeline", "HomeLatestTimeline"):
        urt = (data.get("home") or {}).get("home_timeline_urt") if isinstance(data.get("home"), dict) else None
        return isinstance(urt, dict) and bool(urt.get("instructions"))
    if operation == "TweetDetail":
        conv = data.get("threaded_conversation_with_injections_v2")
        return isinstance(conv, dict) and bool(conv.get("instructions"))
    return True


def _parse_x_created_at(raw: str) -> str:
    s = sanitize_text(raw or "", allow_newlines=False).strip()
    if not s:
        return ""
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|[+-]\d{2}:\d{2})", s):
        return s
    try:
        dt = parsedate_to_datetime(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    except (TypeError, ValueError):
        return s


def _format_duration_ms(ms: Any) -> str:
    try:
        total_sec = max(0, int(round(int(ms) / 1000)))
    except (TypeError, ValueError):
        return ""
    if total_sec <= 0:
        return ""
    mins, secs = divmod(total_sec, 60)
    hours, mins = divmod(mins, 60)
    if hours:
        return f"{hours}:{mins:02d}:{secs:02d}"
    return f"{mins}:{secs:02d}"


def _unwrap_tweet_result(node: Any) -> dict[str, Any] | None:
    if not isinstance(node, dict):
        return None
    cur = node
    for _ in range(4):
        if "result" in cur and isinstance(cur["result"], dict):
            cur = cur["result"]
            continue
        if cur.get("__typename") == "TweetWithVisibilityResults" and isinstance(cur.get("tweet"), dict):
            cur = cur["tweet"]
            continue
        break
    if cur.get("__typename") == "TweetTombstone":
        return None
    if "legacy" in cur or "rest_id" in cur:
        return cur
    return None


def _extract_user(tweet: dict[str, Any]) -> tuple[str, str, str]:
    core = tweet.get("core") or {}
    ures = (core.get("user_results") or {}).get("result") or {}
    uid = sanitize_text(str(ures.get("rest_id") or ""), allow_newlines=False).strip()
    u_core = ures.get("core") or {}
    u_legacy = ures.get("legacy") or {}
    handle = sanitize_text(
        str(u_core.get("screen_name") or u_legacy.get("screen_name") or ""),
        allow_newlines=False,
    ).lstrip("@").strip()
    name = (
        sanitize_text(str(u_core.get("name") or u_legacy.get("name") or ""), allow_newlines=False).strip()
        or handle
        or "unknown"
    )
    return uid, name, handle


def _extract_article_text(tweet: dict[str, Any]) -> str:
    art = ((tweet.get("article") or {}).get("article_results") or {}).get("result") or {}
    if not isinstance(art, dict):
        return ""
    title = str(art.get("title") or "").strip()
    plain = str(art.get("plain_text") or "").strip()
    if not plain:
        blocks = ((art.get("content_state") or {}).get("blocks")) or []
        if isinstance(blocks, list):
            chunks = [str(b.get("text") or "").strip() for b in blocks if isinstance(b, dict) and b.get("text")]
            plain = "\n\n".join(chunks)
    if title and plain:
        return f"{title}\n\n{plain}"
    return plain or title


def _valid_entity_span(raw_text: str, indices: Any, short: str, min_start: int) -> tuple[int, int] | None:
    if (
        isinstance(indices, (list, tuple))
        and len(indices) == 2
        and isinstance(indices[0], int)
        and isinstance(indices[1], int)
    ):
        s, e = indices[0], indices[1]
        if min_start <= s < e <= len(raw_text) and raw_text[s:e] == short:
            return s, e
    return None


def _extract_quoted_status_id(tweet: dict[str, Any]) -> str:
    legacy = tweet.get("legacy") or {}
    q_sid = sanitize_text(str(legacy.get("quoted_status_id_str") or ""), allow_newlines=False).strip()
    if q_sid:
        return q_sid
    q_perm = tweet.get("quoted_status_permalink") or legacy.get("quoted_status_permalink") or {}
    if isinstance(q_perm, dict):
        exp = str(q_perm.get("expanded") or "")
        m = re.search(r"/status/(\d+)", exp)
        if m:
            return m.group(1)
    return ""


def _expand_text_and_media(
    tweet: dict[str, Any],
    post_url: str,
    quoted_url: str = "",
    quoted_status_id: str = "",
) -> tuple[str, list[MediaItem]]:
    legacy = tweet.get("legacy") or {}
    note_res = ((tweet.get("note_tweet") or {}).get("note_tweet_results") or {}).get("result") or {}

    article_text = _extract_article_text(tweet)
    dtr_cut = 0
    is_note_tweet = False
    primary_urls: list[dict[str, Any]] = []
    fallback_urls: list[dict[str, Any]] = []

    if article_text:
        raw_text = article_text
    elif isinstance(note_res, dict) and note_res.get("text"):
        is_note_tweet = True
        raw_text = str(note_res["text"])
        primary_urls = list(((note_res.get("entity_set") or {}).get("urls")) or [])
        fallback_urls = list(((legacy.get("entities") or {}).get("urls")) or [])
    else:
        raw_text = str(legacy.get("full_text") or "")
        dtr = legacy.get("display_text_range")
        if isinstance(dtr, list) and dtr and isinstance(dtr[0], int) and 0 < dtr[0] <= len(raw_text):
            dtr_cut = dtr[0]
        primary_urls = list(((legacy.get("entities") or {}).get("urls")) or [])

    def _matches_quoted_target(expanded: str) -> bool:
        if quoted_url and expanded.rstrip("/") == quoted_url.rstrip("/"):
            return True
        if quoted_status_id and re.search(rf"/status/{re.escape(quoted_status_id)}(?:$|[/?#])", expanded):
            return True
        return False

    indexed_spans: list[tuple[int, int, str]] = []
    unindexed_map: dict[str, str] = {}

    for ent in primary_urls:
        if not isinstance(ent, dict):
            continue
        short = str(ent.get("url") or "").strip()
        expanded = sanitize_text(str(ent.get("expanded_url") or ""), allow_newlines=False).strip()
        if not short or not expanded:
            continue
        repl = "" if _matches_quoted_target(expanded) else expanded
        span = _valid_entity_span(raw_text, ent.get("indices"), short, dtr_cut)
        if span is not None:
            indexed_spans.append((span[0], span[1], repl))
        else:
            unindexed_map[short] = repl

    for ent in fallback_urls:
        if not isinstance(ent, dict):
            continue
        short = str(ent.get("url") or "").strip()
        expanded = sanitize_text(str(ent.get("expanded_url") or ""), allow_newlines=False).strip()
        if not short or not expanded:
            continue
        repl = "" if _matches_quoted_target(expanded) else expanded
        unindexed_map.setdefault(short, repl)

    media_items: list[MediaItem] = []
    ext_media = (
        ((legacy.get("extended_entities") or {}).get("media"))
        or ((legacy.get("entities") or {}).get("media"))
        or []
    )
    seen_media_keys: set[tuple[str, str]] = set()
    for m in ext_media:
        if not isinstance(m, dict):
            continue
        short = str(m.get("url") or "").strip()
        if short:
            span = None if is_note_tweet else _valid_entity_span(raw_text, m.get("indices"), short, dtr_cut)
            if span is not None:
                indexed_spans.append((span[0], span[1], ""))
            else:
                unindexed_map[short] = ""
        mtype = str(m.get("type") or "photo").lower()
        alt_text = ""
        raw_img = sanitize_text(str(m.get("media_url_https") or ""), allow_newlines=False).strip()
        image_url = raw_img if (mtype == "photo" and is_safe_pbs_image_url(raw_img)) else ""
        if mtype == "photo":
            kind = "image"
            dur = ""
            raw_alt = str(m.get("ext_alt_text") or "").strip()
            if raw_alt:
                alt_text = sanitize_text(html.unescape(raw_alt), allow_newlines=True).strip()
        elif mtype == "video":
            kind = "video"
            dur = _format_duration_ms((m.get("video_info") or {}).get("duration_millis"))
        elif mtype == "animated_gif":
            kind = "gif"
            dur = ""
        else:
            kind = "link"
            dur = ""
        expanded_link = sanitize_text(str(m.get("expanded_url") or ""), allow_newlines=False).strip()
        link = expanded_link or post_url or raw_img
        media_id = sanitize_text(str(m.get("id_str") or ""), allow_newlines=False).strip()
        key = (kind, media_id or raw_img or link)
        if link and key not in seen_media_keys:
            seen_media_keys.add(key)
            media_items.append(
                MediaItem(
                    kind=kind,
                    url=link,
                    duration=dur,
                    alt_text=alt_text,
                    image_url=image_url,
                )
            )

    indexed_spans.sort(key=lambda item: (item[0], item[1]), reverse=True)
    text = raw_text
    last_start = len(text) + 1
    for s, e, repl in indexed_spans:
        if e <= last_start:
            text = text[:s] + repl + text[e:]
            last_start = s

    if dtr_cut > 0:
        text = text[dtr_cut:]

    for short in sorted(unindexed_map, key=len, reverse=True):
        repl = unindexed_map[short]
        text = re.sub(rf"{re.escape(short)}(?![A-Za-z0-9_])", lambda _, r=repl: r, text)

    text = sanitize_text(html.unescape(text), allow_newlines=True)
    cleaned_lines = [ln.rstrip() for ln in text.split("\n")]
    text = "\n".join(cleaned_lines).strip()
    return text, media_items


def _parse_quote_node(q_node: Any, *, depth: int = 1) -> QuotePost | None:
    """Parse a quoted tweet node up to depth 2 (`A -> B -> C`)."""
    q_tweet = _unwrap_tweet_result(q_node)
    if q_tweet is None:
        return None
    q_legacy = q_tweet.get("legacy") or {}
    q_id = sanitize_text(str(q_tweet.get("rest_id") or q_legacy.get("id_str") or ""), allow_newlines=False).strip()
    _q_uid, q_name, q_handle = _extract_user(q_tweet)
    q_time = _parse_x_created_at(str(q_legacy.get("created_at") or ""))
    quoted_url = (
        f"https://x.com/{q_handle}/status/{q_id}"
        if (q_handle and q_id)
        else (f"https://x.com/i/status/{q_id}" if q_id else "")
    )

    nested_quote: QuotePost | None = None
    nested_q_sid = ""
    nested_q_url = ""
    if depth < 2:
        nested_q_sid = _extract_quoted_status_id(q_tweet)
        nested_quote = _parse_quote_node(q_tweet.get("quoted_status_result"), depth=depth + 1)
        if nested_quote is not None:
            nested_q_url = nested_quote.url
            if nested_quote.id and not nested_q_sid:
                nested_q_sid = nested_quote.id

    strip_url = nested_q_url if nested_quote is not None else ""
    strip_sid = nested_q_sid if nested_quote is not None else ""
    q_text, q_media = _expand_text_and_media(
        q_tweet,
        quoted_url,
        quoted_url=strip_url,
        quoted_status_id=strip_sid,
    )
    if not q_text and not q_media and nested_quote is None and quoted_url:
        q_text = quoted_url
    if not (q_text or q_media or nested_quote is not None):
        return None
    return QuotePost(
        author_name=q_name,
        author_handle=q_handle,
        created_at=q_time,
        text=q_text,
        url=quoted_url,
        media=tuple(q_media),
        id=q_id,
        quote=nested_quote,
        quoted_status_id=nested_q_sid if depth < 2 else "",
    )


def _parse_tweet_full(node: Any, *, feed: str = "for_you") -> _ParsedTweet | None:
    outer = _unwrap_tweet_result(node)
    if outer is None:
        return None
    outer_legacy = outer.get("legacy") or {}
    _outer_uid, outer_name, outer_handle = _extract_user(outer)
    outer_time = _parse_x_created_at(str(outer_legacy.get("created_at") or ""))

    reposted_by_name = ""
    reposted_by_handle = ""
    reposted_at = ""

    rt_node = outer_legacy.get("retweeted_status_result")
    tweet = _unwrap_tweet_result(rt_node) if rt_node else outer
    if tweet is None:
        tweet = outer
    elif tweet is not outer:
        reposted_by_name = outer_name
        reposted_by_handle = outer_handle
        reposted_at = outer_time

    legacy = tweet.get("legacy") or {}
    pid = sanitize_text(str(tweet.get("rest_id") or legacy.get("id_str") or ""), allow_newlines=False).strip()
    if not pid:
        return None
    author_uid, author_name, author_handle = _extract_user(tweet)
    created_at = _parse_x_created_at(str(legacy.get("created_at") or ""))
    url = f"https://x.com/{author_handle}/status/{pid}" if author_handle else f"https://x.com/i/status/{pid}"
    reply_to_id = sanitize_text(str(legacy.get("in_reply_to_status_id_str") or ""), allow_newlines=False).strip()
    reply_to_uid = sanitize_text(str(legacy.get("in_reply_to_user_id_str") or ""), allow_newlines=False).strip()
    conv_id = sanitize_text(str(legacy.get("conversation_id_str") or ""), allow_newlines=False).strip()

    raw_reply_handle = sanitize_text(str(legacy.get("in_reply_to_screen_name") or ""), allow_newlines=False).lstrip("@").strip()
    reply_to_handle = (
        raw_reply_handle
        if raw_reply_handle and raw_reply_handle.lower() != author_handle.lower()
        else ""
    )

    quoted_sid = _extract_quoted_status_id(tweet)
    quote_post = _parse_quote_node(tweet.get("quoted_status_result"), depth=1)
    quoted_url = quote_post.url if quote_post is not None else ""
    if quote_post is not None and quote_post.id and not quoted_sid:
        quoted_sid = quote_post.id

    text, media = _expand_text_and_media(
        tweet,
        url,
        quoted_url=quoted_url,
        quoted_status_id=quoted_sid if quote_post is not None else "",
    )

    self_thread_id = sanitize_text(
        str(
            ((legacy.get("self_thread") or {}).get("id_str"))
            or ((tweet.get("self_thread") or {}).get("id_str"))
            or ""
        ),
        allow_newlines=False,
    ).strip()
    is_thread = bool(self_thread_id)
    if not is_thread and author_uid and reply_to_uid == author_uid:
        is_thread = True
    if not is_thread and raw_reply_handle and author_handle and raw_reply_handle.lower() == author_handle.lower():
        is_thread = True

    try:
        reply_count = int(legacy.get("reply_count") or 0)
    except (TypeError, ValueError):
        reply_count = 0
    try:
        favorite_count = int(legacy.get("favorite_count") or 0)
    except (TypeError, ValueError):
        favorite_count = 0

    post = Post(
        id=pid,
        author_name=author_name,
        author_handle=author_handle,
        created_at=created_at,
        text=text,
        url=url,
        feed=feed,
        media=media,
        quote=quote_post,
        reposted_by_name=reposted_by_name,
        reposted_by_handle=reposted_by_handle,
        reposted_at=reposted_at,
        reply_to_handle=reply_to_handle,
        is_thread=is_thread,
        has_replies=reply_count > 0,
    )
    return _ParsedTweet(
        post=post,
        author_uid=author_uid,
        reply_to_id=reply_to_id,
        reply_to_uid=reply_to_uid,
        self_thread_id=self_thread_id,
        conversation_id=conv_id,
        quoted_status_id=quoted_sid,
        favorite_count=favorite_count,
    )


def _has_renderable_content(p: Post) -> bool:
    return bool(p.text.strip() or p.media or p.quote is not None)


def _post_to_thread_step(p: Post) -> ThreadStep:
    return ThreadStep(
        id=p.id,
        created_at=p.created_at,
        text=p.text.strip(),
        url=p.url,
        media=tuple(p.root_media()),
        quote=p.quote,
    )


def _same_author(a: _ParsedTweet, b: _ParsedTweet) -> bool:
    if a.author_uid and b.author_uid:
        return a.author_uid == b.author_uid
    if a.post.author_handle and b.post.author_handle:
        return a.post.author_handle.lower() == b.post.author_handle.lower()
    return False


def _post_as_quote(
    p: Post,
    *,
    reply_to_id: str = "",
    depth: int = 0,
    include_nested_quote: bool = True,
) -> QuotePost:
    nested: QuotePost | None = None
    q_sid = ""
    if include_nested_quote and p.quote is not None:
        nested = QuotePost(
            author_name=p.quote.author_name,
            author_handle=p.quote.author_handle,
            created_at=p.quote.created_at,
            text=p.quote.text,
            url=p.quote.url,
            media=p.quote.media,
            id=p.quote.id,
        )
        q_sid = p.quote.id
    return QuotePost(
        author_name=p.author_name,
        author_handle=p.author_handle,
        created_at=p.created_at,
        text=p.text.strip(),
        url=p.url,
        media=tuple(p.root_media()),
        id=p.id,
        reply_to_id=reply_to_id,
        depth=depth,
        quote=nested,
        quoted_status_id=q_sid,
    )


def _strip_hydrated_quote_url_from_text(text: str, target_url: str, target_id: str) -> str:
    s = text
    if target_url:
        s = re.sub(rf"\s*{re.escape(target_url)}/?(?=$|\s)", "", s)
    if target_id:
        s = re.sub(rf"\s*https://(?:x|twitter)\.com/[^\s/]+/status/{re.escape(target_id)}/?(?=$|\s)", "", s)
    return s.strip()


def _hydrate_stub_depth2_quote(
    qp: QuotePost | None,
    by_id: dict[str, _ParsedTweet],
) -> QuotePost | None:
    if qp is None:
        return None
    if qp.quote is not None or not qp.quoted_status_id:
        return qp
    target_node = by_id.get(qp.quoted_status_id)
    if target_node is None:
        return qp
    hydrated_leaf = _post_as_quote(target_node.post, include_nested_quote=False)
    cleaned_txt = _strip_hydrated_quote_url_from_text(qp.text, hydrated_leaf.url, hydrated_leaf.id)
    return QuotePost(
        author_name=qp.author_name,
        author_handle=qp.author_handle,
        created_at=qp.created_at,
        text=cleaned_txt,
        url=qp.url,
        media=qp.media,
        id=qp.id,
        reply_to_id=qp.reply_to_id,
        depth=qp.depth,
        quote=hydrated_leaf,
        quoted_status_id=qp.quoted_status_id,
    )


def _stitch_timeline_nodes(nodes: list[_ParsedTweet]) -> list[Post]:
    if not nodes:
        return []

    by_id: dict[str, _ParsedTweet] = {}
    for n in nodes:
        by_id.setdefault(n.post.id, n)

    ordered_asc = sorted(by_id.values(), key=lambda n: (parse_timestamp(n.post.created_at), n.post.id))

    absorbed_to_root: dict[str, str] = {}
    for n in ordered_asc:
        for tid in n.post.step_ids():
            if tid and tid not in by_id:
                absorbed_to_root.setdefault(tid, n.post.id)

    self_children: dict[str, list[_ParsedTweet]] = {}
    absorbed_ids: set[str] = set()
    for n in ordered_asc:
        rto = absorbed_to_root.get(n.reply_to_id, n.reply_to_id)
        if rto and rto in by_id and rto != n.post.id:
            parent_node = by_id[rto]
            if _same_author(parent_node, n):
                self_children.setdefault(rto, []).append(n)
                absorbed_ids.add(n.post.id)

    for root in ordered_asc:
        if root.post.id in absorbed_ids or root.post.id not in self_children:
            continue
        root.post.is_thread = True
        visited = {root.post.id}
        stack_order: list[_ParsedTweet] = []

        def _dfs(pid: str) -> None:
            for child in self_children.get(pid, []):
                if child.post.id in visited:
                    continue
                visited.add(child.post.id)
                stack_order.append(child)
                _dfs(child.post.id)

        _dfs(root.post.id)
        seen_step_ids = {st.id for st in root.post.thread_steps if st.id}
        for child in stack_order:
            if child.post.id not in seen_step_ids and _has_renderable_content(child.post):
                seen_step_ids.add(child.post.id)
                root.post.thread_steps.append(_post_to_thread_step(child.post))
            for sub_st in child.post.thread_steps:
                if sub_st.id and sub_st.id not in seen_step_ids:
                    seen_step_ids.add(sub_st.id)
                    root.post.thread_steps.append(sub_st)

    for n in ordered_asc:
        n.post.quote = _hydrate_stub_depth2_quote(n.post.quote, by_id)
        if n.post.id in absorbed_ids or n.post.parent_posts:
            continue
        rto = absorbed_to_root.get(n.reply_to_id, n.reply_to_id)
        if rto and rto in by_id and not _same_author(by_id[rto], n):
            chain_rev: list[QuotePost] = []
            seen_anc = {n.post.id}
            cur = rto
            while cur and cur in by_id and cur not in seen_anc and len(chain_rev) < 10:
                seen_anc.add(cur)
                anc = by_id[cur]
                if _has_renderable_content(anc.post):
                    chain_rev.append(_post_as_quote(anc.post, reply_to_id=anc.reply_to_id))
                cur = absorbed_to_root.get(anc.reply_to_id, anc.reply_to_id)
            if chain_rev:
                n.post.parent_posts = list(reversed(chain_rev))

    return [n.post for n in by_id.values() if n.post.id not in absorbed_ids]


def _parse_timeline_nodes(payload: dict[str, Any], *, feed: str = "for_you") -> tuple[list[_ParsedTweet], str | None]:
    instructions = (
        (((payload.get("data") or {}).get("home") or {}).get("home_timeline_urt") or {}).get("instructions")
        or []
    )
    entries: list[dict[str, Any]] = []
    for inst in instructions:
        if not isinstance(inst, dict):
            continue
        itype = inst.get("type")
        if itype == "TimelineAddEntries" and isinstance(inst.get("entries"), list):
            entries.extend(e for e in inst["entries"] if isinstance(e, dict))
        elif itype == "TimelineReplaceEntry" and isinstance(inst.get("entry"), dict):
            entries.append(inst["entry"])

    nodes: list[_ParsedTweet] = []
    bottom_cursor: str | None = None

    for entry in entries:
        entry_id = str(entry.get("entryId") or "")
        if entry_id.startswith(("promoted-", "who-to-follow-", "cursor-top-")):
            continue
        content = entry.get("content") or {}
        ctype = content.get("entryType") or content.get("__typename") or ""

        if ctype == "TimelineTimelineCursor" or entry_id.startswith("cursor-bottom-"):
            if content.get("cursorType") == "Bottom" and content.get("value"):
                bottom_cursor = str(content["value"])
            continue

        if ctype == "TimelineTimelineItem":
            item_content = content.get("itemContent") or {}
            if item_content.get("promotedMetadata"):
                continue
            parsed = _parse_tweet_full(item_content.get("tweet_results"), feed=feed)
            if parsed is not None:
                nodes.append(parsed)
            continue

        if ctype == "TimelineTimelineModule":
            items = content.get("items") or []
            mod_nodes: list[_ParsedTweet] = []
            has_module_cursor = False
            for mod_item in items:
                if not isinstance(mod_item, dict):
                    continue
                ic = ((mod_item.get("item") or {}).get("itemContent")) or {}
                if ic.get("promotedMetadata"):
                    continue
                ictype = ic.get("itemType") or ic.get("__typename") or ""
                if ictype == "TimelineTimelineCursor":
                    has_module_cursor = True
                    continue
                parsed = _parse_tweet_full(ic.get("tweet_results"), feed=feed)
                if parsed is not None:
                    mod_nodes.append(parsed)
            if not mod_nodes:
                continue

            first = mod_nodes[0]
            run_end = 1
            while run_end < len(mod_nodes) and _same_author(first, mod_nodes[run_end]):
                run_end += 1

            conv_ids = (((content.get("metadata") or {}).get("conversationMetadata") or {}).get("allTweetIds")) or []
            has_footer = bool(content.get("footer"))
            has_thread_hint = has_footer or has_module_cursor or (isinstance(conv_ids, list) and len(conv_ids) > run_end)

            if run_end > 1:
                first.post.is_thread = True
                seen_step_ids = {st.id for st in first.post.thread_steps if st.id}
                for mn in mod_nodes[1:run_end]:
                    if mn.post.id not in seen_step_ids and _has_renderable_content(mn.post):
                        seen_step_ids.add(mn.post.id)
                        first.post.thread_steps.append(_post_to_thread_step(mn.post))
                nodes.append(first)
                mod_by_id = {mn.post.id: mn for mn in mod_nodes}
                for mn in mod_nodes[run_end:]:
                    if mn.reply_to_id and mn.reply_to_id in mod_by_id and not mn.post.parent_posts:
                        parent_mn = mod_by_id[mn.reply_to_id]
                        mn.post.parent_posts = [_post_as_quote(parent_mn.post, reply_to_id=parent_mn.reply_to_id)]
                    nodes.append(mn)
            elif len(mod_nodes) > 1:
                mod_by_id = {mn.post.id: mn for mn in mod_nodes}
                referenced_parents: set[str] = set()
                for mn in mod_nodes[1:]:
                    if mn.reply_to_id and mn.reply_to_id in mod_by_id:
                        chain_rev: list[QuotePost] = []
                        seen_anc = {mn.post.id}
                        cur_anc = mn.reply_to_id
                        while cur_anc and cur_anc in mod_by_id and cur_anc not in seen_anc:
                            seen_anc.add(cur_anc)
                            referenced_parents.add(cur_anc)
                            anc = mod_by_id[cur_anc]
                            if _has_renderable_content(anc.post):
                                chain_rev.append(_post_as_quote(anc.post, reply_to_id=anc.reply_to_id))
                            cur_anc = anc.reply_to_id
                        if chain_rev and not mn.post.parent_posts:
                            mn.post.parent_posts = list(reversed(chain_rev))
                for mn in mod_nodes:
                    if mn.post.id not in referenced_parents:
                        nodes.append(mn)
            else:
                if has_thread_hint:
                    first.post.is_thread = True
                nodes.append(first)

    return nodes, bottom_cursor


def parse_timeline_response(payload: dict[str, Any], *, feed: str = "for_you") -> tuple[list[Post], str | None]:
    nodes, cursor = _parse_timeline_nodes(payload, feed=feed)
    return _stitch_timeline_nodes(nodes), cursor


def _extract_tweet_detail_nodes(
    payload: dict[str, Any],
    *,
    feed: str,
    root_handle: str,
) -> tuple[list[_ParsedTweet], list[str]]:
    instructions = (
        (((payload.get("data") or {}).get("threaded_conversation_with_injections_v2") or {}).get("instructions"))
        or []
    )
    entries: list[dict[str, Any]] = []
    extra_module_items: list[dict[str, Any]] = []
    for inst in instructions:
        if not isinstance(inst, dict):
            continue
        if isinstance(inst.get("entries"), list):
            entries.extend(e for e in inst["entries"] if isinstance(e, dict))
        if isinstance(inst.get("entry"), dict):
            entries.append(inst["entry"])
        if isinstance(inst.get("moduleItems"), list):
            extra_module_items.extend(m for m in inst["moduleItems"] if isinstance(m, dict))

    collected: list[_ParsedTweet] = []
    cursors: list[str] = []

    def _add(node: Any) -> _ParsedTweet | None:
        parsed = _parse_tweet_full(node, feed=feed)
        if parsed is not None:
            collected.append(parsed)
        return parsed

    for entry in entries:
        content = entry.get("content") or {}
        ctype = content.get("entryType") or content.get("__typename") or ""
        if ctype == "TimelineTimelineCursor" and content.get("value"):
            if content.get("cursorType") in _THREAD_CURSORS:
                cursors.append(str(content["value"]))
            continue
        if ctype == "TimelineTimelineItem":
            ic = content.get("itemContent") or {}
            ictype = ic.get("itemType") or ic.get("__typename") or ""
            if ictype == "TimelineTimelineCursor" and ic.get("value"):
                if ic.get("cursorType") in _THREAD_CURSORS:
                    cursors.append(str(ic["value"]))
                continue
            _add(ic.get("tweet_results"))
        elif ctype == "TimelineTimelineModule":
            mod_has_root_author = False
            mod_tweet_count = 0
            mod_cursors: list[str] = []
            for mod_item in content.get("items") or []:
                if not isinstance(mod_item, dict):
                    continue
                ic = ((mod_item.get("item") or {}).get("itemContent")) or {}
                ictype = ic.get("itemType") or ic.get("__typename") or ""
                if ictype == "TimelineTimelineCursor" and ic.get("value"):
                    if ic.get("cursorType") in _THREAD_CURSORS:
                        mod_cursors.append(str(ic["value"]))
                    continue
                parsed = _add(ic.get("tweet_results"))
                if parsed is not None:
                    mod_tweet_count += 1
                    if root_handle and parsed.post.author_handle.lower() == root_handle:
                        mod_has_root_author = True
            if mod_has_root_author or mod_tweet_count == 0:
                cursors.extend(mod_cursors)

    for mod_item in extra_module_items:
        ic = ((mod_item.get("item") or {}).get("itemContent")) or {}
        ictype = ic.get("itemType") or ic.get("__typename") or ""
        if ictype == "TimelineTimelineCursor" and ic.get("value"):
            if ic.get("cursorType") in _THREAD_CURSORS:
                cursors.append(str(ic["value"]))
            continue
        _add(ic.get("tweet_results"))

    return collected, cursors


def _build_thread_context(
    collected: list[_ParsedTweet],
    root_post: Post,
) -> ThreadContext:
    by_id: dict[str, _ParsedTweet] = {}
    for n in collected:
        by_id.setdefault(n.post.id, n)

    for n in by_id.values():
        n.post.quote = _hydrate_stub_depth2_quote(n.post.quote, by_id)

    root_node = by_id.get(root_post.id)
    focal_quote = (
        _hydrate_stub_depth2_quote(root_node.post.quote if root_node else root_post.quote, by_id)
        if (root_node or root_post.quote)
        else None
    )
    root_handle = root_post.author_handle.lower()
    root_uid = root_node.author_uid if root_node else ""
    root_stid = root_node.self_thread_id if root_node else ""
    root_conv = root_node.conversation_id if root_node else ""
    root_created = parse_timestamp(root_post.created_at)

    parents_rev: list[QuotePost] = []
    visited_up = {root_post.id}
    cur_parent = root_node.reply_to_id if root_node else ""
    while cur_parent and cur_parent in by_id and cur_parent not in visited_up and len(parents_rev) < 25:
        visited_up.add(cur_parent)
        pnode = by_id[cur_parent]
        if not root_stid and pnode.self_thread_id and pnode.post.author_handle.lower() == root_handle:
            root_stid = pnode.self_thread_id
        if _has_renderable_content(pnode.post):
            parents_rev.append(_post_as_quote(pnode.post, reply_to_id=pnode.reply_to_id))
        cur_parent = pnode.reply_to_id
    parents = list(reversed(parents_rev))

    ordered = sorted(by_id.values(), key=lambda n: (parse_timestamp(n.post.created_at), n.post.id))
    self_children: dict[str, list[_ParsedTweet]] = {}
    for n in ordered:
        if not n.reply_to_id or n.post.id == root_post.id:
            continue
        if root_handle and n.post.author_handle.lower() != root_handle:
            continue
        self_children.setdefault(n.reply_to_id, []).append(n)

    depth_memo: dict[str, int] = {}

    def _depth(pid: str, seen_d: set[str]) -> int:
        if pid in depth_memo:
            return depth_memo[pid]
        best = 0
        for ch in self_children.get(pid, []):
            if ch.post.id not in seen_d:
                seen_d.add(ch.post.id)
                best = max(best, 1 + _depth(ch.post.id, seen_d))
                seen_d.remove(ch.post.id)
        depth_memo[pid] = best
        return best

    steps: list[ThreadStep] = []
    step_id_set: set[str] = set()
    visited = set(visited_up)
    last_id = root_post.id

    def _record_step(ch_post: Post) -> None:
        nonlocal last_id
        if _has_renderable_content(ch_post):
            steps.append(_post_to_thread_step(ch_post))
            step_id_set.add(ch_post.id)
        last_id = ch_post.id

    def _walk_self(pid: str) -> None:
        kids = list(self_children.get(pid, []))
        kids.sort(
            key=lambda ch: (
                -_depth(ch.post.id, {pid, ch.post.id}),
                parse_timestamp(ch.post.created_at),
                ch.post.id,
            )
        )
        for ch in kids:
            if ch.post.id in visited:
                continue
            visited.add(ch.post.id)
            _record_step(ch.post)
            _walk_self(ch.post.id)

    _walk_self(root_post.id)

    for n in ordered:
        if n.post.id in visited:
            continue
        if root_handle and n.post.author_handle.lower() != root_handle:
            continue
        if root_created and parse_timestamp(n.post.created_at) and parse_timestamp(n.post.created_at) < root_created:
            continue
        matches_stid = bool(root_stid and n.self_thread_id == root_stid)
        matches_conv_self = bool(
            root_conv
            and n.conversation_id == root_conv
            and n.reply_to_id not in by_id
            and ((root_uid and n.reply_to_uid == root_uid) or n.reply_to_id == root_post.id)
        )
        if not (matches_stid or matches_conv_self):
            continue
        visited.add(n.post.id)
        _record_step(n.post)

    ancestor_ids = visited_up - {root_post.id}
    focal_targets = {root_post.id, last_id} | step_id_set
    cand_nodes: list[_ParsedTweet] = []
    seen_cand: set[str] = set(visited)
    descendant_ids: set[str] = set(focal_targets)
    for n in collected:
        pid = n.post.id
        if pid in seen_cand or not n.reply_to_id:
            continue
        if n.reply_to_id in ancestor_ids:
            continue
        direct_descendant = n.reply_to_id in descendant_ids
        same_conv = bool(not ancestor_ids and root_conv and n.conversation_id == root_conv)
        if not (direct_descendant or same_conv):
            continue
        seen_cand.add(pid)
        descendant_ids.add(pid)
        if _has_renderable_content(n.post):
            cand_nodes.append(n)

    root_targets = {root_post.id, last_id} | step_id_set
    cand_by_id = {n.post.id: n for n in cand_nodes}
    branch_roots: list[_ParsedTweet] = []
    branch_children: dict[str, list[_ParsedTweet]] = {}
    for n in cand_nodes:
        if n.reply_to_id in root_targets or n.reply_to_id not in cand_by_id:
            branch_roots.append(n)
        else:
            branch_children.setdefault(n.reply_to_id, []).append(n)

    branches: list[tuple[bool, int, int, list[tuple[_ParsedTweet, int]]]] = []
    for orig_idx, br in enumerate(branch_roots):
        flat_branch: list[tuple[_ParsedTweet, int]] = [(br, 0)]
        seen_b = {br.post.id}

        def _collect_sub(parent_id: str, cur_depth: int) -> None:
            for ch in branch_children.get(parent_id, []):
                if ch.post.id in seen_b:
                    continue
                seen_b.add(ch.post.id)
                flat_branch.append((ch, cur_depth))
                _collect_sub(ch.post.id, cur_depth + 1)

        _collect_sub(br.post.id, 1)
        author_engaged = bool(
            root_handle
            and any(node.post.author_handle.lower() == root_handle for node, _depth_lvl in flat_branch)
        )
        branches.append((author_engaged, br.favorite_count, orig_idx, flat_branch))

    branches.sort(key=lambda item: (-int(item[0]), -item[1], item[2]))

    comments: list[QuotePost] = []
    for _engaged, _likes, _oidx, flat_branch in branches:
        for node, depth_lvl in flat_branch:
            if not _has_renderable_content(node.post):
                continue
            comments.append(
                _post_as_quote(
                    node.post,
                    reply_to_id=node.reply_to_id,
                    depth=depth_lvl,
                )
            )
            if len(comments) >= 30:
                break
        if len(comments) >= 30:
            break

    return ThreadContext(
        parents=parents,
        steps=steps,
        comments=comments,
        focal_quote=focal_quote,
        found_focal=(root_node is not None),
    )


def parse_tweet_detail_thread(payload: dict[str, Any], root_post: Post) -> ThreadContext:
    collected, _cursors = _extract_tweet_detail_nodes(
        payload,
        feed=root_post.feed,
        root_handle=root_post.author_handle.lower(),
    )
    return _build_thread_context(collected, root_post)


class XClient:
    """Thread-safe, strictly read-only X GraphQL client using auth_token + ct0."""

    def __init__(
        self,
        auth: XAuth,
        *,
        query_ids: dict[str, str] | None = None,
        features: dict[str, bool] | None = None,
        http_get_json: Callable[[str, dict[str, str]], dict[str, Any]] | None = None,
        sleep_fn: Callable[[float], None] = time.sleep,
        timeout: int = 25,
    ) -> None:
        self.auth = auth
        self.query_ids = dict(DEFAULT_QUERY_IDS)
        if query_ids:
            for op, qid in query_ids.items():
                if op in VALID_OPERATIONS and is_valid_query_id(qid):
                    self.query_ids[op] = qid.strip()
        self.features = dict(DEFAULT_FEATURES)
        if features:
            for fk, fv in features.items():
                if isinstance(fk, str) and isinstance(fv, bool):
                    self.features[fk] = fv
        self._http_get_json = http_get_json or self._default_get_json
        self._sleep = sleep_fn
        self.timeout = timeout

    def _headers(self) -> dict[str, str]:
        return {
            "Authorization": f"Bearer {self.auth.bearer_token}",
            "Cookie": f"auth_token={self.auth.auth_token}; ct0={self.auth.ct0}",
            "x-csrf-token": self.auth.ct0,
            "x-twitter-auth-type": "OAuth2Session",
            "x-twitter-active-user": "yes",
            "x-twitter-client-language": "en",
            "User-Agent": self.auth.user_agent,
            "Accept": "*/*",
            "Accept-Encoding": "gzip",
            "Origin": "https://x.com",
            "Referer": "https://x.com/home",
            "Sec-Fetch-Dest": "empty",
            "Sec-Fetch-Mode": "cors",
            "Sec-Fetch-Site": "same-origin",
        }

    def _read_http_error_detail(self, exc: urllib.error.HTTPError) -> str:
        try:
            err_raw = exc.read(65536)
            err_raw = _gunzip_if_needed(
                err_raw,
                exc.headers.get("Content-Encoding") if exc.headers else "",
                max_bytes=_MAX_ERROR_DETAIL_BYTES,
            )
            text = err_raw.decode("utf-8", errors="replace").strip()
            if not text:
                return ""
            try:
                parsed = json.loads(text)
                msg = _extract_graphql_error_messages(parsed)
                if msg:
                    return msg
            except ValueError:
                pass
            return sanitize_text(text, allow_newlines=False).strip()[:180]
        except Exception:
            return ""

    def _default_get_json(self, url: str, headers: dict[str, str]) -> dict[str, Any]:
        req = urllib.request.Request(url, headers=headers, method="GET")
        try:
            with _OPENER.open(req, timeout=self.timeout) as resp:
                cl_hdr = resp.headers.get("Content-Length") if resp.headers else None
                if cl_hdr:
                    try:
                        if int(cl_hdr) > MAX_GRAPHQL_COMPRESSED_BYTES:
                            raise AdapterError(
                                f"X response exceeds {MAX_GRAPHQL_COMPRESSED_BYTES // (1024 * 1024)} MiB cap"
                            )
                    except ValueError:
                        pass
                chunks: list[bytes] = []
                total = 0
                while True:
                    blk = resp.read(65536)
                    if not blk:
                        break
                    total += len(blk)
                    if total > MAX_GRAPHQL_COMPRESSED_BYTES:
                        raise AdapterError(
                            f"X response exceeds {MAX_GRAPHQL_COMPRESSED_BYTES // (1024 * 1024)} MiB cap"
                        )
                    chunks.append(blk)
                raw_body = b"".join(chunks)
                if not raw_body:
                    raise NetworkTransientError("empty response from x.com")
                enc = (resp.headers.get("Content-Encoding") or "") if resp.headers else ""
                raw = _gunzip_if_needed(raw_body, enc, max_bytes=MAX_GRAPHQL_JSON_BYTES)
                return json.loads(raw.decode("utf-8"))
        except urllib.error.HTTPError as exc:
            try:
                if 300 <= exc.code < 400:
                    raise AuthRejectedError(
                        "X redirected the request (expired session or bot check)."
                    ) from exc
                if exc.code in (401, 403):
                    detail = self._read_http_error_detail(exc)
                    fmt_hint = diagnose_cookie_format(self.auth.auth_token, self.auth.ct0)
                    parts = [f"X rejected session cookies (HTTP {exc.code})"]
                    if detail:
                        parts.append(detail)
                    if fmt_hint:
                        parts.append(fmt_hint)
                    raise AuthRejectedError(": ".join(parts)) from exc
                if exc.code == 429:
                    raise AdapterError("X rate-limited requests (HTTP 429). Wait a few minutes and try again.") from exc
                if exc.code in (500, 502, 503, 504):
                    raise NetworkTransientError(f"X temporary server error (HTTP {exc.code})") from exc
                if exc.code in (400, 404):
                    detail = self._read_http_error_detail(exc)
                    suffix = f": {detail}" if detail else ""
                    raise AdapterError(
                        f"X returned HTTP {exc.code}{suffix} "
                        "(run 'xskim auth --curl' with a fresh DevTools cURL to update query IDs)."
                    ) from exc
                detail = self._read_http_error_detail(exc)
                suffix = f": {detail}" if detail else ""
                raise AdapterError(f"X returned HTTP {exc.code}{suffix}") from exc
            finally:
                exc.close()
        except urllib.error.URLError as exc:
            raise NetworkTransientError(f"network error reaching x.com: {exc.reason}") from exc
        except (
            http.client.HTTPException,
            EOFError,
            zlib.error,
            gzip.BadGzipFile,
            ConnectionError,
            TimeoutError,
            ssl.SSLError,
        ) as exc:
            raise NetworkTransientError(f"connection to x.com dropped mid-response ({type(exc).__name__})") from exc
        except (ValueError, OSError) as exc:
            raise AdapterError(f"invalid response from x.com: {exc}") from exc

    def _graphql_get(
        self,
        operation: str,
        variables: dict[str, Any],
        *,
        field_toggles: dict[str, bool] | None = None,
    ) -> dict[str, Any]:
        qid = self.query_ids[operation]
        params: dict[str, str] = {
            "variables": json.dumps(variables, separators=(",", ":")),
            "features": json.dumps(self.features, separators=(",", ":")),
        }
        if field_toggles:
            params["fieldToggles"] = json.dumps(field_toggles, separators=(",", ":"))
        url = f"https://x.com/i/api/graphql/{qid}/{operation}?{urllib.parse.urlencode(params)}"
        payload = self._http_get_json(url, self._headers())
        err_msg, err_codes = _extract_graphql_errors(payload)
        if err_msg:
            if err_codes & _AUTH_ERROR_CODES:
                raise AuthRejectedError(f"X rejected session: {err_msg}")
            if not _has_operation_subtree(operation, payload):
                raise AdapterError(f"X: {err_msg}")
        return payload

    def fetch(
        self,
        feed: str,
        seen_ids: set[str],
        limit: int = 200,
    ) -> list[Post]:
        if feed not in FEED_OPERATIONS:
            raise AdapterError(f"unknown feed: {feed!r}")
        if feed == "for_you":
            limit = min(limit, FOR_YOU_MAX_POSTS)
        operation = FEED_OPERATIONS[feed]

        collected: dict[str, _ParsedTweet] = {}
        absorbed_in_fetch: set[str] = set()
        cursor: str | None = None
        max_pages = max(1, min(25, (limit // 15) + 2))

        for page in range(max_pages):
            count = min(40, max(20, limit - len(collected)))
            variables: dict[str, Any] = {
                "count": count,
                "includePromotedContent": False,
                "latestControlAvailable": True,
                "requestContext": "launch",
            }
            if cursor:
                variables["cursor"] = cursor

            payload = self._graphql_get(operation, variables)
            page_nodes, next_cursor = _parse_timeline_nodes(payload, feed=feed)
            if not page_nodes:
                break

            added_this_page = 0
            for node in page_nodes:
                pid = node.post.id
                if pid in seen_ids or pid in absorbed_in_fetch:
                    continue
                if pid not in collected:
                    collected[pid] = node
                    for tid in node.post.step_ids():
                        absorbed_in_fetch.add(tid)
                        collected.pop(tid, None)
                    added_this_page += 1
                    if len(collected) >= limit:
                        break

            if len(collected) >= limit or added_this_page == 0:
                break
            if not next_cursor or next_cursor == cursor:
                break
            cursor = next_cursor
            if page + 1 < max_pages:
                self._sleep(1.0)

        stitched = _stitch_timeline_nodes(list(collected.values()))
        ordered = sorted(stitched, key=lambda p: (p.sort_timestamp(), p.id), reverse=True)
        return ordered[:limit]

    def fetch_thread(self, post: Post, *, follow_cursors: bool = True) -> ThreadContext:
        base_vars: dict[str, Any] = {
            "focalTweetId": post.id,
            "referrer": "home",
            "with_rux_injections": False,
            "rankingMode": "Likes",
            "includePromotedContent": False,
            "withCommunity": True,
            "withQuickPromoteEligibilityTweetFields": False,
            "withBirdwatchNotes": False,
            "withVoice": True,
            "withV2Timeline": True,
        }
        payload = self._graphql_get(
            "TweetDetail",
            base_vars,
            field_toggles=TWEET_DETAIL_FIELD_TOGGLES,
        )
        root_handle = post.author_handle.lower()
        all_nodes, cursors = _extract_tweet_detail_nodes(payload, feed=post.feed, root_handle=root_handle)
        if not follow_cursors:
            return _build_thread_context(all_nodes, post)
        seen_cursors: set[str] = set()
        for _ in range(3):
            next_cur = next((c for c in cursors if c and c not in seen_cursors), "")
            if not next_cur:
                break
            seen_cursors.add(next_cur)
            try:
                more = self._graphql_get(
                    "TweetDetail",
                    {**base_vars, "cursor": next_cur},
                    field_toggles=TWEET_DETAIL_FIELD_TOGGLES,
                )
            except AdapterError:
                break
            more_nodes, more_cursors = _extract_tweet_detail_nodes(more, feed=post.feed, root_handle=root_handle)
            all_nodes.extend(more_nodes)
            cursors = more_cursors
        return _build_thread_context(all_nodes, post)
