"""Python 3.9+, run from the repository with the pinned Lean on PATH."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
top = Path("Four.lean")
proofs = set(Path("Four").rglob("*.lean")) | {top}
manifest = Path("Replay.lean").read_text(encoding="utf8").split("def main", 1)[0]
modules = re.findall(r'`(Four(?:\.\w+)?)\b', manifest)
ordered = [Path(*name.split(".")).with_suffix(".lean") for name in modules]
if set(ordered) != proofs or len(ordered) != len(proofs):
    raise SystemExit("Replay list and source files disagree")
forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|elab|macro|opaque|set_option|implemented_by|extern)\b|sorryAx|ofReduce(Bool|Nat)")
for file in ordered + list(map(Path, ["Audit.lean", "Replay.lean", "lakefile.toml",
                                     "lean-toolchain", "lake-manifest.json", "verify.py"])):
    raw = file.read_bytes().replace(b"\r\n", b"\n")
    if file in proofs and (m := forbidden.search(raw.decode("utf8"))):
        raise SystemExit(f"Forbidden token in {file}: {m.group()}")
    print(hashlib.sha256(raw).hexdigest(), file.as_posix())
print(f"LF SHA-256. Source scan OK for {len(ordered)} proof modules.", flush=True)
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version)
if "version 4.19.0," not in version:
    raise SystemExit("Use the pinned Lean release")
subprocess.run(["lake", "--version"], check=True)

with tempfile.TemporaryDirectory(dir=root) as work:
    out = Path(work)
    (out / "Four").mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out)
    def check(*args):
        command = ["lean", "-DwarningAsError=true", *map(str, args)]
        print("$", " ".join(command).replace(str(out), "<fresh>").replace("\\", "/"), flush=True)
        subprocess.run(command, check=True, env=env)
        print("exit 0", flush=True)
    for file in ordered:
        check("-o", out / file.with_suffix(".olean"), file)
    check("Audit.lean")
    check("--run", "Replay.lean")
print("PASS", flush=True)
