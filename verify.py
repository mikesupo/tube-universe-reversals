"""Check proof code, statement compatibility, Claude's file and the reported axioms."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

os.chdir(Path(__file__).resolve().parent)
src = Path("TubeUniverseReversals.lean")
audit = Path("Audit.lean")
external = Path("ClaudeChecks.lean")
original = Path("review/gemini-code-1797040300761.txt")
source, test, check = [p.read_text(encoding="utf-8") for p in (src,audit,external)]
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

if sha(external) != "09061fb25f29ac28374dd777a6ad598d51dac501f9ec0e9719829ce9f90d1b83":
    raise SystemExit("Claude's supplied proof file changed.")
# Recover the original text by reversing the two naming edits and the three proof bodies.
body = test[test.index("import TubeUniverseReversals"):test.index("end NeonContract")+len("end NeonContract")]
recovered = body.replace("import TubeUniverseReversals","import Mathlib").replace("NeonContract","TubeUniverse")
recovered, n = re.subn(r"^  exact TubeUniverse\..*$", "  sorry", recovered, flags=re.M)
if n != 3 or recovered.strip() != original.read_text(encoding="utf-8").strip():
    raise SystemExit("Neon's statements differ from the submitted text.")
if set(sys.argv[1:]) - {"--fetch"}:
    raise SystemExit("Usage: python verify.py [--fetch]")
if "--fetch" in sys.argv:
    imports = re.findall(r"^import (\S+)$", source, re.M)
    subprocess.run(["lake", "exe", "cache", "get", *imports], check=True)
def lean(*args):
    proc = subprocess.run(["lake", "env", "lean", *map(str,args)],
                          stdout=subprocess.PIPE,encoding="utf-8")
    print(proc.stdout,end="")
    proc.check_returncode()
    return proc.stdout
if "version 4.19.0," not in lean("--version"):
    raise SystemExit("Use the Lean version in lean-toolchain.")
for file in (src,audit,external,original):
    print(sha(file), file.as_posix())
if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source+"\n"+test+"\n"+check):
    raise SystemExit("Review compiled source for a placeholder or unapproved declaration.")
lib=Path(".lake/build/lib/lean")
lib.mkdir(parents=True,exist_ok=True)
target=lib/(src.stem+".olean")
target.unlink(missing_ok=True)
lean("-DwarningAsError=true","-o",target,src)
report=lean("-DwarningAsError=true",audit)+lean("-DwarningAsError=true",external)
expected=re.findall(r"^#print axioms (\S+)$",test+"\n"+check,re.M)
reported=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",report)
if len(set(expected))!=69 or sorted(expected)!=sorted(k for k,_ in reported):
    raise SystemExit("Audit coverage mismatch.")
allowed={"propext","Classical.choice","Quot.sound"}
for name,body in reported:
    extra={a.strip() for a in body.split(",")}-allowed
    if extra:
        raise SystemExit(f"Unexpected axioms on {name}: {extra}")
print("PASS | 69 distinct declarations, including 3 Neon statement checks and Claude's mixed_headline. Standard axioms only.")
