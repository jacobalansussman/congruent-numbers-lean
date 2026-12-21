import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Congruent numbers and the weak BSD hypothesis

`IsCongruentNumber` asks for three positive rational sides of a right triangle.
`congruentCurve n` is the Weierstrass model, elliptic for `n ≠ 0`.

`HasseWeil.HasMeromorphicContinuation` specifies agreement for real part above `3/2`.
`WeierstrassCurve.Affine.NumberField.WeakBSD` adds equality of order and finrank.
The final theorem takes this predicate as an argument.
-/

namespace HasseWeil

variable {K : Type*} [Field K] [NumberField K]

/-- The $L$-series of `E` has the meromorphic continuation `L` if `L` is meromorphic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$.
Absolute convergence is not a separate field of this predicate. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

end HasseWeil

namespace WeierstrassCurve.Affine

open HasseWeil

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)

/-- Weak BSD asserts that the L-series admits a meromorphic continuation
whose order at one equals the Mordell–Weil rank. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

end NumberField

end WeierstrassCurve.Affine

namespace CongruentNumbers

/-- A natural number `n` is a **congruent number** if it is the area of a right-angled triangle
with positive rational side lengths `a, b, c`. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (n : ℚ)

/-- The model `E_n : y² = x³ - n² x` over `ℚ`, elliptic if `n ≠ 0`. -/
def congruentCurve (n : ℕ) : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -((n : ℚ) ^ 2), a₆ := 0 }

end CongruentNumbers
