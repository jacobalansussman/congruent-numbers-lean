import CongruentNumbers.DFT2D_Full
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Theta series and one-dimensional Poisson summation

`scaleC` fixes the normalization of `thetaN` in the two parity cases.
The scale is positive for `0 < n`.

`poisson1D_even` uses the Jacobi theta transformation.
`poisson1D_odd` uses its derivative for the linear weight.

`ThetaFuncEq` combines the identities. `ThetaGlobalFE` proves the transformation.
-/

namespace CongruentNumbers

open Complex Real

/-- Scaling constant `C_n`: `2√2 · n` for odd `n`, `2n` for even `n`. -/
noncomputable def scaleC (n : ℕ) : ℝ :=
  if n % 2 = 1 then 2 * Real.sqrt 2 * (n : ℝ) else 2 * (n : ℝ)

lemma scaleC_pos {n : ℕ} (hn : 0 < n) : 0 < scaleC n := by
  unfold scaleC
  split_ifs
  · positivity
  · positivity

/-- The 2D Gaussian-integer theta series `Θ_n(t)` associated to `E_n : y² = x³ - n² x`. -/
noncomputable def thetaN (n : ℕ) (t : ℝ) : ℂ :=
  (1 / 4 : ℂ) * ∑' p : ℤ × ℤ,
    chiN n p.1 p.2 * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
      Complex.exp (-(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ) / (scaleC n : ℂ))

private lemma cpow_half_ofReal_pos {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hx.le, Real.sqrt_eq_rpow]

/-- Even 1D coset Poisson summation via `jacobiTheta₂_functional_equation`. -/
lemma poisson1D_even {M : ℕ} (hM : 0 < M) (r : ℤ) {α : ℝ} (hα : 0 < α) :
    ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2) =
    (1 / ((M : ℂ) * (Real.sqrt α : ℂ))) *
      ∑' u : ℤ, eMod M (r * u) *
        Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hsqrtC : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  set z : ℂ := (r : ℂ) / (M : ℂ)
  set τ : ℂ := Complex.I / ((M : ℂ) ^ 2 * (α : ℂ))
  have hfe := jacobiTheta₂_functional_equation z τ
  have hnegIτ : -Complex.I * τ = ((1 / ((M : ℝ) ^ 2 * α) : ℝ) : ℂ) := by
    simp only [τ]; push_cast; field_simp [hMC, hαC]; simp [Complex.I_sq]
  have hsqrt_inv : 1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) = (M : ℂ) * (Real.sqrt α : ℂ) := by
    rw [hnegIτ, cpow_half_ofReal_pos (by positivity), Real.sqrt_div' 1 (by positivity),
      Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg M)]
    push_cast; field_simp [hMC, hsqrtC]
  have hlhs : jacobiTheta₂ z τ =
      ∑' u : ℤ, eMod M (r * u) *
        Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) := by
    unfold jacobiTheta₂ jacobiTheta₂_term eMod
    refine tsum_congr fun u => ?_
    rw [← Complex.exp_add]
    congr 1; simp only [z, τ]; push_cast; field_simp [hMC, hαC]
    ring_nf; simp [Complex.I_sq]; ring
  have hrhs : Complex.exp (-(Real.pi : ℂ) * Complex.I * z ^ 2 / τ) *
        jacobiTheta₂ (z / τ) (-1 / τ) =
      ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2) := by
    unfold jacobiTheta₂ jacobiTheta₂_term
    rw [← tsum_mul_left]
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply, ← Complex.exp_add]
    congr 1; simp only [z, τ]; push_cast; field_simp [hMC, hαC, Complex.I_ne_zero]
    ring_nf
  rw [hlhs, hsqrt_inv, mul_assoc, hrhs] at hfe
  calc ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)
      = (1 / ((M : ℂ) * (Real.sqrt α : ℂ))) *
          (((M : ℂ) * (Real.sqrt α : ℂ)) *
            ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)) := by
          field_simp [hMC, hsqrtC]
    _ = _ := by rw [← hfe]

/-- Odd (weighted) 1D coset Poisson summation via `jacobiTheta₂'_functional_equation`. -/
lemma poisson1D_odd {M : ℕ} (hM : 0 < M) (r : ℤ) {α : ℝ} (hα : 0 < α) :
    ∑' k : ℤ, ((r + (M : ℤ) * k : ℤ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2) =
    (-Complex.I / ((M : ℂ) ^ 2 * (α : ℂ) * (Real.sqrt α : ℂ))) *
      ∑' u : ℤ, (u : ℂ) * eMod M (r * u) *
        Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hsqrtC : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set z : ℂ := (r : ℂ) / (M : ℂ)
  set τ : ℂ := Complex.I / ((M : ℂ) ^ 2 * (α : ℂ))
  have hfe := jacobiTheta₂'_functional_equation z τ
  have hτ_im : 0 < (-1 / τ).im := by
    have h1 : -1 / τ = Complex.I * ((M : ℂ) ^ 2 * (α : ℂ)) := by
      simp only [τ]; field_simp [hMC, hαC, Complex.I_ne_zero]; simp [Complex.I_sq]
    rw [h1]
    have h2 : (Complex.I * ((M : ℂ) ^ 2 * (α : ℂ))).im = (M : ℝ) ^ 2 * α := by
      have hcast : ((M : ℂ) ^ 2 * (α : ℂ)) = (((M : ℝ) ^ 2 * α : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h2]; positivity
  have hnegIτ : -Complex.I * τ = ((1 / ((M : ℝ) ^ 2 * α) : ℝ) : ℂ) := by
    simp only [τ]; push_cast; field_simp [hMC, hαC]; simp [Complex.I_sq]
  have hsqrt_inv : 1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) = (M : ℂ) * (Real.sqrt α : ℂ) := by
    rw [hnegIτ, cpow_half_ofReal_pos (by positivity), Real.sqrt_div' 1 (by positivity),
      Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg M)]
    push_cast; field_simp [hMC, hsqrtC]
  have hlhs : jacobiTheta₂' z τ =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑' u : ℤ, (u : ℂ) * eMod M (r * u) *
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) := by
    unfold jacobiTheta₂' jacobiTheta₂'_term jacobiTheta₂_term eMod
    rw [← tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [mul_assoc (u : ℂ), ← Complex.exp_add]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * z + (Real.pi : ℂ) * Complex.I * (u : ℂ) ^ 2 * τ =
        2 * (Real.pi : ℂ) * Complex.I * ((r * u : ℤ) : ℂ) / (M : ℂ) +
          -(Real.pi : ℂ) * (u : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ)) := by
      simp only [z, τ]; push_cast; field_simp [hMC, hαC]; ring_nf; simp [Complex.I_sq]; ring
    rw [harg]; ring
  have hsum1 := (summable_jacobiTheta₂'_term_iff (z / τ) (-1 / τ)).mpr hτ_im
  have hsum2 := ((summable_jacobiTheta₂_term_iff (z / τ) (-1 / τ)).mpr hτ_im).mul_left (2 * (Real.pi : ℂ) * Complex.I * z)
  have hcomb : jacobiTheta₂' (z / τ) (-1 / τ) - 2 * (Real.pi : ℂ) * Complex.I * z * jacobiTheta₂ (z / τ) (-1 / τ) =
      ∑' k : ℤ, (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) - z)) * jacobiTheta₂_term k (z / τ) (-1 / τ) := by
    unfold jacobiTheta₂' jacobiTheta₂
    rw [← tsum_mul_left, ← hsum1.tsum_sub hsum2]
    refine tsum_congr fun k => ?_
    unfold jacobiTheta₂'_term; ring
  have hrhs : Complex.exp (-(Real.pi : ℂ) * Complex.I * z ^ 2 / τ) *
        (jacobiTheta₂' (z / τ) (-1 / τ) - 2 * (Real.pi : ℂ) * Complex.I * z * jacobiTheta₂ (z / τ) (-1 / τ)) =
      -(2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)) *
        ∑' k : ℤ, ((r + (M : ℤ) * k : ℤ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2) := by
    rw [hcomb, ← tsum_mul_left, ← tsum_mul_left]
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply, jacobiTheta₂_term]
    have hexp : Complex.exp (-(Real.pi : ℂ) * Complex.I * z ^ 2 / τ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(k : ℂ)) * (z / τ) +
            (Real.pi : ℂ) * Complex.I * (-(k : ℂ)) ^ 2 * (-1 / τ)) =
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2) := by
      rw [← Complex.exp_add]; congr 1
      simp only [z, τ]; push_cast; field_simp [hMC, hαC, Complex.I_ne_zero]
      ring_nf
    have hcoeff : 2 * (Real.pi : ℂ) * Complex.I * (-(k : ℂ) - z) =
        -(2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)) * ((r + (M : ℤ) * k : ℤ) : ℂ) := by
      simp only [z]; push_cast; field_simp [hMC]; ring
    calc Complex.exp (-(Real.pi : ℂ) * Complex.I * z ^ 2 / τ) *
            (2 * (Real.pi : ℂ) * Complex.I * (↑(-k) - z) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ↑(-k) * (z / τ) +
                (Real.pi : ℂ) * Complex.I * ↑(-k) ^ 2 * (-1 / τ)))
        = (2 * (Real.pi : ℂ) * Complex.I * (-(k : ℂ) - z)) *
            (Complex.exp (-(Real.pi : ℂ) * Complex.I * z ^ 2 / τ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(k : ℂ)) * (z / τ) +
                (Real.pi : ℂ) * Complex.I * (-(k : ℂ)) ^ 2 * (-1 / τ))) := by push_cast; ring
      _ = _ := by rw [hcoeff, hexp]; ring
  have hfe' : (2 * (Real.pi : ℂ) * Complex.I) *
        ∑' u : ℤ, (u : ℂ) * eMod M (r * u) *
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) =
      (-2 * (Real.pi : ℂ) * (M : ℂ) ^ 2 * (α : ℂ) * (Real.sqrt α : ℂ)) *
        ∑' k : ℤ, ((r + (M : ℤ) * k : ℤ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2) := by
    rw [← hlhs, hfe, hsqrt_inv]
    have hassoc : ((M : ℂ) * (Real.sqrt α : ℂ)) * Complex.exp (-(Real.pi : ℂ) * Complex.I * z ^ 2 / τ) / τ *
          (jacobiTheta₂' (z / τ) (-1 / τ) - 2 * (Real.pi : ℂ) * Complex.I * z * jacobiTheta₂ (z / τ) (-1 / τ)) =
        (((M : ℂ) * (Real.sqrt α : ℂ)) / τ) *
          (Complex.exp (-(Real.pi : ℂ) * Complex.I * z ^ 2 / τ) *
            (jacobiTheta₂' (z / τ) (-1 / τ) - 2 * (Real.pi : ℂ) * Complex.I * z * jacobiTheta₂ (z / τ) (-1 / τ))) := by
      ring
    rw [hassoc, hrhs, ← mul_assoc]
    congr 1
    simp only [τ]
    field_simp [hMC, hαC, Complex.I_ne_zero]
  have hfac_ne : (-2 * (Real.pi : ℂ) * (M : ℂ) ^ 2 * (α : ℂ) * (Real.sqrt α : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hpiC) (pow_ne_zero 2 hMC)) hαC) hsqrtC
    norm_num
  apply mul_left_cancel₀ hfac_ne
  rw [← hfe']
  field_simp [hMC, hαC, hsqrtC]

end CongruentNumbers
