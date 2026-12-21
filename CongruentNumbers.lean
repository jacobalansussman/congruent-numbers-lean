import CongruentNumbers.MellinMain

/-!
# Congruent Numbers (`n ≡ 5, 6, 7 mod 8`) from Weak BSD

Root entry point for the Lean 4 formalization of the classical Congruent Number Theorem
from Weak Birch–Swinnerton-Dyer:

* `CongruentNumbers.congruent_of_mod_eight_of_weakBSD`:
  Every squarefree positive integer `n ≡ 5, 6, 7 (mod 8)` is the area of a rational
  right triangle, assuming `WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve n)`.
-/
