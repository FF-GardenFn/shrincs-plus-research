"""Census verification, including tests against independent explorer observations."""
import tempfile
from pathlib import Path

_scratch = Path(__file__).resolve().parents[2] / ".test-scratch"
_scratch.mkdir(exist_ok=True)
tempfile.tempdir = str(_scratch)
