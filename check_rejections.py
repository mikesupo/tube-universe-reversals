"""Optional negative controls. Run after verify.py. Never edit the supplied proof."""
from pathlib import Path
import os
import subprocess
import tempfile

root=Path(__file__).resolve().parent
os.chdir(root)
src=Path("Audit.lean").read_text(encoding="utf-8")
if not Path(".lake/build/lib/lean/TubeUniverseReversals.olean").is_file():
    raise SystemExit("First compile the source with verify.py.")
cases=[
    ("lower the proposed ceiling","m - 1 ≤ 2 * k - 3 := by","m - 1 ≤ 2 * k - 4 := by"),
    ("change the excess law","L i * max (z - α i) 0","L i * max (z - α i) 1")
]
for label,needle,replacement in cases:
    if src.count(needle)!=1:
        raise ValueError(needle)
    with tempfile.TemporaryDirectory(dir=root) as d:
        path=Path(d)/"Mutation.lean"
        path.write_text(src.replace(needle,replacement),encoding="utf-8")
        p=subprocess.run(["lake","env","lean","-DwarningAsError=true",str(path.relative_to(root))],
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8")
        if p.returncode==0 or "type mismatch" not in p.stdout.lower():
            raise SystemExit("Unexpected result for "+label+"\n"+p.stdout[:600])
        print("REJECTED |",label,"| Lean type mismatch")
print("PASS | 2 deliberate mutations rejected. These checks concern the proof interface.")
