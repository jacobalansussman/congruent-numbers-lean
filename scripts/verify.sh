#!/usr/bin/env bash
# Run from a fresh checkout. This script never updates the lockfile.
set -euo pipefail
cd "$(dirname "$0")/.."
test -s lake-manifest.json || { echo 'Restore the manifest or bootstrap once with lake update.' >&2; exit 1; }
python3 - <<'PY'
import json, re, hashlib, pathlib, sys
P=pathlib.Path
manifest=P("lake-manifest.json").read_bytes()
packages=json.loads(manifest)["packages"]
pin="d13f23b723b8a846827a245b89c10fc7d3f11612"
if [x.get('rev') for x in packages if x['name']=='mathlib']!=[pin]:
    sys.exit("unexpected Mathlib manifest revision")
tool="leanprover/lean4:v4.34.1"
for p in [P('lean-toolchain'),P('.lake/packages/mathlib/lean-toolchain')]:
    if p.read_text().strip()!=tool:sys.exit("unexpected toolchain at "+str(p))
print("manifest SHA256", hashlib.sha256(manifest).hexdigest())
files=[P("CongruentNumbers.lean"),*sorted(P('CongruentNumbers').glob('*.lean'))]
if len(files)!=18:sys.exit("review the changed source inventory")
for p in files:
    data=p.read_bytes()
    print(hashlib.sha256(data).hexdigest(),p)
    if re.search(r'\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool)\b',data.decode()):
        sys.exit("review flagged token (comments included) in "+str(p))
PY
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
test -z "$(git -C .lake/packages/mathlib status --porcelain --untracked-files=no)"
if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then git rev-parse HEAD; git status --short; fi
lake --version
lake env lean --version
lake build CongruentNumbers
lake env bash -euc '
  for src in CongruentNumbers/*.lean CongruentNumbers.lean; do
    echo "elaborating $src"
    lean -DautoImplicit=false -DwarningAsError=true "$src"
  done
'
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean -DautoImplicit=false -DwarningAsError=true --stdin <<'LEAN' | tee "$report"
import CongruentNumbers
open CongruentNumbers
#check @CongruentNumbers.congruent_of_mod_eight_of_weakBSD
#print axioms CongruentNumbers.congruent_of_mod_eight_of_weakBSD
example {n : ℕ} (hn0 : 0 < n) (hn : Squarefree n)
    (hmod : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)
    (hbsd : WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve n)) :
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (n : ℚ) :=
  congruent_of_mod_eight_of_weakBSD hn0 hn hmod hbsd
LEAN
python3 - "$report" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
m=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s)
if len(m)!=1 or sorted(x.strip() for x in m[0].split(','))!=sorted(['propext','Classical.choice','Quot.sound']):
    sys.exit("inspect the axiom report or changed Lean output format")
PY
lake env leanchecker --verbose --fresh CongruentNumbers
echo "Root replay completed."
