#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
modules=(Erdos273 Selfridge Half Bridge)
sha256sum -c SHA256SUMS
diff -u <(git ls-files | grep -vx SHA256SUMS | LC_ALL=C sort) <(cut -c67- SHA256SUMS | LC_ALL=C sort)
diff -u <(printf '%s.lean\n' "${modules[@]}" | LC_ALL=C sort) <(git ls-files '*.lean' | LC_ALL=C sort)
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b' "${modules[@]/%/.lean}"; then
    echo 'Disallowed Lean source token' >&2
    exit 1
fi
rm -rf .lake/build
lean --version
lake exe cache get \
    Mathlib.NumberTheory.LucasPrimality \
    Mathlib.Tactic.Ring \
    Mathlib.Algebra.Group.Pointwise.Set.Basic \
    Mathlib.Algebra.Module.Submodule.Lattice \
    Mathlib.RingTheory.Ideal.Defs \
    Mathlib.RingTheory.Int.Basic \
    Mathlib.Data.Int.CardIntervalMod \
    Mathlib.Data.Nat.Cast.Field \
    Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
python3 scripts/check_types.py
lake build
for m in "${modules[@]}"; do
    echo "Replaying $m"
    lake env leanchecker "$m"
done
python3 scripts/audit.py "${modules[@]}"
python3 scripts/gate0.py
sha256sum --quiet -c SHA256SUMS
echo 'PASS verification'
