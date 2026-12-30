"""Enumerate public declarations from compiled modules, then audit each one."""
import re
import subprocess
import sys


def lean(source):
    p = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                       stdout=subprocess.PIPE)
    if p.returncode:
        raise SystemExit(p.stdout or "Lean audit failed")
    return p.stdout


modules = sys.argv[1:]
imports = "".join(f"import {m}\n" for m in modules)
inventory = lean(imports + """
import Lean
open Lean
run_cmd
  let env ← getEnv
  for mod in [""" + ", ".join("`" + m for m in modules) + """] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "missing module {mod}"
    for c in env.header.moduleData[idx]!.constants do
      unless isPrivateName c.name || c.name.isInternal do
        IO.println s!"PUBLIC {mod} {c.name}"
""")
decls = []
seen = set()
for line in inventory.splitlines():
    if line.startswith("PUBLIC "):
        _, module, name = line.split()
        seen.add(module)
        decls.append(name)
if seen != set(modules) or len(set(decls)) != len(decls):
    raise SystemExit("Bad declaration inventory\n" + inventory)
output = lean(imports + "set_option linter.auxLemma false\n" +
              "".join(f"#print axioms {name}\n" for name in sorted(decls)))
print(output, end="")
pending = set(decls)
for line in output.splitlines():
    match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])", line)
    if not match or match[1] not in pending:
        raise SystemExit("Unexpected audit output: " + line)
    if match[2] and set(match[2].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected dependency: " + line)
    pending.remove(match[1])
if pending:
    raise SystemExit(f"Missing reports: {pending}")
print(f"PASS {len(decls)} public declarations in {len(seen)} modules")
