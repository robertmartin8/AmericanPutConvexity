"""Replay the American put hypertranscendence theorems with the project's Lean audit tool."""

import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
MODULE = "AmericanPutConvexity.Hypertranscendence"


def main():
    source = ROOT / "AmericanPutConvexity" / "Hypertranscendence.lean"
    names = re.findall(r"^#print axioms (AmericanPutConvexity\.[\w.]+)$", source.read_text(), re.M)
    if len(set(names)) != 7 or "AmericanPutConvexity.StatementCheck.audited_statement" not in names:
        raise RuntimeError("Unexpected theorem list")
    subprocess.run(["lake", "build", MODULE], cwd=ROOT, check=True)
    tool = (ROOT / "tools" / "ProofDependencyAudit.lean").read_text()
    # Keep the existing closure walker, negative controls and replay logic.
    first = tool.index("def auditRoots : Array Name := #[")
    last = tool.index("def allowedAxioms", first)
    roots = ",\n  ".join("`" + name for name in names)
    tool = tool[:first] + "def auditRoots : Array Name := #[\n  " + roots + "]\n\n" + tool[last:]
    old = "withImportModules #[{ module := `AmericanPutConvexity.Stopping.AEHorizonCurvature }]"
    if tool.count(old) != 1:
        raise RuntimeError("Unexpected audit import")
    tool = tool.replace(old, "withImportModules #[{ module := `" + MODULE + " }]")
    with TemporaryDirectory() as folder:
        path = Path(folder) / "ReplayHypertranscendence.lean"
        path.write_text(tool)
        out = ROOT / ".lake" / "hypertranscendence-audit.json"
        subprocess.run(["lake", "env", "lean", "--run", str(path), str(out), "--replay"],
                       cwd=ROOT, check=True)
        data = json.loads(out.read_text())
    if (data["roots"] != names or not data["fresh_kernel_replay_passed"]
            or not data["negative_controls_passed"]
            or set(data["axioms"]) != {"propext", "Classical.choice", "Quot.sound"}):
        raise RuntimeError("Proof audit failed")


if __name__ == "__main__":
    main()
