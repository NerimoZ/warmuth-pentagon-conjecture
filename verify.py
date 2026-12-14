"""Run with lake env python -B verify.py after fetching Mathlib's cache."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, PYTHONUTF8="1")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")


def call(*args):
    print("+", *[str(arg).replace(ENV.get("AUDIT_TEMP", "<none>"), "<fresh>") for arg in args],
          flush=True)
    proc = subprocess.run(args, cwd=ROOT, env=ENV, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    if proc.returncode:
        raise SystemExit(proc.returncode)
    return proc.stdout


def formal():
    version = call("lean", "--version")
    if "version 4.19.0," not in version:
        raise SystemExit("Expected Lean 4.19.0")
    src = (ROOT / "PentagonCode.lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", src):
        raise SystemExit("Unexpected proof shortcut")
    with tempfile.TemporaryDirectory(prefix="pentagon-") as tmp:
        ENV["AUDIT_TEMP"] = tmp
        ENV["LEAN_PATH"] = os.pathsep.join(filter(None, (tmp, ENV.get("LEAN_PATH"))))
        out = Path(tmp) / "PentagonCode.olean"
        lean = ("lean", "-j1", "-DwarningAsError=true")
        call(*lean, "-o", out, "PentagonCode.lean")
        if not out.is_file():
            raise SystemExit("Missing fresh object")
        report = call(*lean, "checks/Statements.lean")
        seen = set()
        for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report):
            if {s.strip() for s in body.split(",")} - ALLOWED:
                raise SystemExit("Unexpected axiom for " + name)
            seen.add(name.split(".")[-1])
        if not {"joined_bounds", "joined_limit", "vc_exact", "strict_conjecture_false"} <= seen:
            raise SystemExit("Missing final declaration")
        print("Axiom reports checked", len(seen))
        call(*lean, "--run", "checks/Replay.lean", out)
    print("Formal audit passed.")


def executable():
    for path in ("pentagon.py", "checks/check_pentagon_three.py", "checks/all_counts.py",
                 "checks/stress.py"):
        call(sys.executable, "-B", path)
    print("Executable checks passed.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--formal"], ["--tests"]):
        raise SystemExit("Options are --formal or --tests. Omit for both.")
    if "--formal" not in sys.argv:
        executable()
    if "--tests" not in sys.argv:
        formal()
