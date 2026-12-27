#!/usr/bin/env python3
"""Independent endpoint replay helper; execute with lake env python3."""
import os, re, subprocess, tempfile
from pathlib import Path
root = Path(__file__).resolve().parent
endpoint = "HilbertMax.Geometric"
with tempfile.TemporaryDirectory(prefix="hilbert-replay-") as tmp:
    out = Path(tmp)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([tmp, env.get("LEAN_PATH", "")])
    done = []
    def run(*cmd):
        print("+", *cmd, flush=True)
        return subprocess.check_output(cmd, text=True, cwd=root, env=env)
    def build(module):
        if module in done:
            return
        rel = Path(*module.split("."))
        source = (root / rel).with_suffix(".lean")
        if not source.is_file():
            return  # upstream Lake workspace
        for dep in re.findall(r"^import\s+([\w.]+)", source.read_text(), re.M):
            build(dep)
        obj = (out / rel).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(run("lean", "-E", "hasSorry", "--root=" + str(root), "-o", str(obj), str(source)), end="")
        done.append(module)
    build(endpoint)
    assert len(done) == 51, done
    for module in done:
        print(run("leanchecker", "--verbose", module), end="")
    audit = out / "Audit.lean"
    audit.write_text(f"import {endpoint}\n#print axioms HilbertMax.theorem_A_deformations\n")
    report = run("lean", "-E", "hasSorry", str(audit))
    print(report, end="")
    match = re.search(r"depends on axioms: \[([^\]]*)\]", report)
    if match:
        assert set(x.strip() for x in match[1].split(",")) <= {"propext", "Classical.choice", "Quot.sound"}, report
    else:
        assert "does not depend on any axioms" in report, report
    print(f"Endpoint checked ({len(done)} local modules)")
