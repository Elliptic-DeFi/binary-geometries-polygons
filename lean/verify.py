"""Run inside lake env after installing the dependencies, with Python 3.10+."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

src = Path(__file__).resolve().parent

def run(*args, fail=False):
    print("+", *args, flush=True)
    r = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", errors="replace")
    print(r.stdout, end="", flush=True)
    if (not fail and r.returncode != 0) or (fail and r.returncode == 0):
        raise SystemExit(f"Unexpected exit code {r.returncode}")
    return r.stdout

def require(test, msg):
    if not test:
        raise SystemExit(msg)

for line in (src / "SHA256SUMS.txt").read_text().splitlines():
    expected, name = line.split(None, 1)
    name = name.lstrip("*")
    require(hashlib.sha256((src / name).read_bytes()).hexdigest() == expected.lower(),
            f"File changed: {name}")
proof_modules = [
    "Polygons", "Certificate", "Audit", "Solution",
    "LamDefinition", "LamCycle", "LamPoints", "LamDimension", "LamGeometry", "LamControls", "LamSolution",
    "AllCycle", "AllPoints", "AllGeometry", "AllSolution", "AllControls",
]
challenge_modules = ["Challenge", "LamChallenge", "AllChallenge"]
forbidden = r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|opaque|run_cmd|elab|macro)\b'
for name in proof_modules:
    code = (src / (name + ".lean")).read_text(encoding="utf-8")
    require(not re.search(forbidden, code), f"Check proof source in {name}.lean")
for name in challenge_modules:
    code = (src / (name + ".lean")).read_text(encoding="utf-8")
    require(code.count("sorry") == 1, f"Challenge module {name}.lean must contain exactly one deliberate sorry")

version = run("lean", "--version")
require("4.36.0" in version, "Use Lean 4.36.0")
with tempfile.TemporaryDirectory() as folder:
    paths = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    os.environ["LEAN_PATH"] = os.pathsep.join([folder] + [
        str(Path(p).resolve()) for p in paths if p and Path(p).resolve() != src
    ])
    old = Path.cwd()
    os.chdir(folder)
    try:
        for f in ["Polygons.lean", "Certificate.lean", "Audit.lean", "Bad.lean"]:
            p = src / (f + ".txt" if f == "Bad.lean" else f)
            Path(f).write_bytes(p.read_bytes())
        for module in ["Polygons", "Certificate"]:
            result = run("lean", "-o", module + ".olean", module + ".lean")
            require("warning:" not in result, "Lean warning")
        actual = run("lean", "Audit.lean")
        expected = (src / "axioms.txt").read_text(encoding="utf-8")
        require(actual.split() == expected.split(), "Unexpected axiom output")
        require(actual.count("[propext, Classical.choice, Quot.sound]") == 18,
                "Unexpected axiom list")
        bad = run("lean", "Bad.lean", fail=True)
        require(bad.count("is false") == 2 and "power 3 2 6 = 2" in bad
                and "power 3 0 6 = 1" in bad, "Unexpected negative-control failure")
        for module in ["Polygons", "Certificate"]:
            replay = run("leanchecker", "-v", module)
            require("replaying " + module in replay, "Kernel replay missing")
    finally:
        os.chdir(old)
print("PASS: 2 modules, 18 axiom reports, 2 negative controls, 2 kernel replays.")
