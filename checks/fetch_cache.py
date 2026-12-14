"""Download the Mathlib cache for exactly the Lean source imports and their dependencies."""
from pathlib import Path
from subprocess import run

root = Path(__file__).resolve().parents[1]
src = (root / "PentagonCode.lean").read_text(encoding="utf-8")
modules = [s.split()[1] for s in src.splitlines() if s.startswith("import Mathlib.")]
if not modules:
    raise SystemExit("No Mathlib imports found")
run(["lake", "exe", "cache", "get", *modules], cwd=root, check=True)
