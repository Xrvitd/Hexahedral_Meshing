"""Exact decimal I/O for the unbounded integer coordinates of rational meshes."""

from decimal import Decimal


def integer_text(n):
    try:
        return str(n)
    except ValueError:
        if not isinstance(n, int):
            raise
        return format(Decimal(n), "f")


def integer(s):
    try:
        return int(s)
    except ValueError:
        if isinstance(s, bytes):
            s = s.decode("ascii")
        tail = s[1:] if s and s[0] in "+-" else s
        if not tail.isascii() or not tail.isdigit():
            raise
        return int(Decimal(s))
