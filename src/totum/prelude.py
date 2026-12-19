"""Explicit imports for the names already given to Totum programs."""

import totum as _totum

__all__ = _totum.__all__
globals().update({name: getattr(_totum, name) for name in __all__})
