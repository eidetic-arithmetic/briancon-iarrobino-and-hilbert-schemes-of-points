"""Topological order of local Mathlib-dependent imports. Std is built by verify.sh."""

from pathlib import Path
import sys


def deps(name):
    for line in Path(name + ".lean").read_text().splitlines():
        if line.startswith("import "):
            yield line.split()[1]


seen = set()
active = set()
order = []


def visit(name):
    if name.startswith(("Mathlib.", "Std.", "Lean.")) or name in {"Std", "Lean"} or name in seen:
        return
    if name in active:
        raise ValueError(f"import cycle at {name}")
    active.add(name)
    for dep in deps(name):
        visit(dep)
    active.remove(name)
    seen.add(name)
    order.append(name)


visit("Audit")
order.clear()
visit("GeometryAudit")
if len(sys.argv) == 1:
    print(*order, sep="\n")
elif sys.argv[1:] == ["--imports"]:
    print(*sorted({d for name in order for d in deps(name) if d.startswith("Mathlib.")}))
else:
    raise SystemExit("usage: module-order.py [--imports]")
