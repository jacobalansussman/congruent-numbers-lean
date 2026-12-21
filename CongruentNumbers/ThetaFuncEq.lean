import CongruentNumbers.PoissonTheta

/-!
# Weighted Poisson summation on two-dimensional cosets

We bound shifted Gaussians and linearly weighted Gaussians.
The summability lemmas justify the products and changes of index.

`poisson2D_coset` combines the one-dimensional formulas for a positive
modulus and a positive real scale on a pair of residue classes.
The global transformation is proved in `ThetaGlobalFE`.
-/

namespace CongruentNumbers

open Complex Real

/-- 1D Gaussian summability for shifted lattices `(r + M * k)^2`. -/
lemma summable_norm_cexp_shift {M : ℕ} (hM : 0 < M) (r : ℤ) {α : ℝ} (hα : 0 < α) :
    Summable fun k : ℤ =>
      ‖Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)‖ := by
  have h1 : ∀ k : ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)‖ =
      Real.exp (-Real.pi * α * (r : ℝ) ^ 2) *
        ‖jacobiTheta₂_term k (Complex.I * ((M : ℂ) * (α : ℂ) * (r : ℂ)))
          (Complex.I * ((M : ℂ) ^ 2 * (α : ℂ)))‖ := by
    intro k
    rw [Complex.norm_exp, jacobiTheta₂_term, Complex.norm_exp, ← Real.exp_add]
    congr 1
    have hre1 : (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2).re =
        -Real.pi * α * ((r : ℝ) + (M : ℝ) * (k : ℝ)) ^ 2 := by
      rw [show -(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2 =
        ((-Real.pi * α * ((r : ℝ) + (M : ℝ) * (k : ℝ)) ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_re _
    have hre2 : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (Complex.I * ((M : ℂ) * (α : ℂ) * (r : ℂ))) +
        (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * (Complex.I * ((M : ℂ) ^ 2 * (α : ℂ)))).re =
        -2 * Real.pi * α * (M : ℝ) * (r : ℝ) * (k : ℝ) - Real.pi * α * (M : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (Complex.I * ((M : ℂ) * (α : ℂ) * (r : ℂ))) +
          (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * (Complex.I * ((M : ℂ) ^ 2 * (α : ℂ))) =
          ((-2 * Real.pi * α * (M : ℝ) * (r : ℝ) * (k : ℝ) - Real.pi * α * (M : ℝ) ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination (2 * (Real.pi : ℂ) * (k : ℂ) * ((M : ℂ) * (α : ℂ) * (r : ℂ)) +
          (Real.pi : ℂ) * (k : ℂ) ^ 2 * ((M : ℂ) ^ 2 * (α : ℂ))) * Complex.I_sq
      rw [harg]; exact Complex.ofReal_re _
    rw [hre1, hre2]; ring
  simp_rw [h1]
  have hτ : 0 < (Complex.I * ((M : ℂ) ^ 2 * (α : ℂ))).im := by
    have hcast : ((M : ℂ) ^ 2 * (α : ℂ)) = (((M : ℝ) ^ 2 * α : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring_nf; positivity
  exact ((summable_jacobiTheta₂_term_iff _ _).mpr hτ).norm.mul_left _

lemma summable_norm_mul_cexp_shift {M : ℕ} (hM : 0 < M) (r : ℤ) {α : ℝ} (hα : 0 < α) :
    Summable fun k : ℤ =>
      ‖((r + (M : ℤ) * k : ℤ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)‖ := by
  have hτ : 0 < (Complex.I * ((M : ℂ) ^ 2 * (α : ℂ))).im := by
    have hcast : ((M : ℂ) ^ 2 * (α : ℂ)) = (((M : ℝ) ^ 2 * α : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring_nf; positivity
  have hs0 := summable_norm_cexp_shift hM r hα
  have hs1 : Summable fun k : ℤ =>
      ‖(k : ℂ) * Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)‖ := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hbd : ∀ k : ℤ,
        ‖(k : ℂ) * Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)‖ =
        (Real.exp (-Real.pi * α * (r : ℝ) ^ 2) / (2 * Real.pi)) *
          ‖jacobiTheta₂'_term k (Complex.I * ((M : ℂ) * (α : ℂ) * (r : ℂ)))
            (Complex.I * ((M : ℂ) ^ 2 * (α : ℂ)))‖ := by
      intro k
      unfold jacobiTheta₂'_term jacobiTheta₂_term
      simp only [norm_mul, Complex.norm_exp, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have hre1 : (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2).re =
          -Real.pi * α * ((r : ℝ) + (M : ℝ) * (k : ℝ)) ^ 2 := by
        rw [show -(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2 =
          ((-Real.pi * α * ((r : ℝ) + (M : ℝ) * (k : ℝ)) ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_re _
      have hre2 : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (Complex.I * ((M : ℂ) * (α : ℂ) * (r : ℂ))) +
          (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * (Complex.I * ((M : ℂ) ^ 2 * (α : ℂ)))).re =
          -2 * Real.pi * α * (M : ℝ) * (r : ℝ) * (k : ℝ) - Real.pi * α * (M : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (Complex.I * ((M : ℂ) * (α : ℂ) * (r : ℂ))) +
            (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * (Complex.I * ((M : ℂ) ^ 2 * (α : ℂ))) =
            ((-2 * Real.pi * α * (M : ℝ) * (r : ℝ) * (k : ℝ) - Real.pi * α * (M : ℝ) ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) := by
          push_cast
          linear_combination (2 * (Real.pi : ℂ) * (k : ℂ) * ((M : ℂ) * (α : ℂ) * (r : ℂ)) +
            (Real.pi : ℂ) * (k : ℂ) ^ 2 * ((M : ℂ) ^ 2 * (α : ℂ))) * Complex.I_sq
        rw [harg]; exact Complex.ofReal_re _
      rw [hre1, hre2]
      have hexp : Real.exp (-Real.pi * α * ((r : ℝ) + (M : ℝ) * (k : ℝ)) ^ 2) =
          Real.exp (-Real.pi * α * (r : ℝ) ^ 2) *
          Real.exp (-2 * Real.pi * α * (M : ℝ) * (r : ℝ) * (k : ℝ) - Real.pi * α * (M : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; field_simp [h2pi]
    simp_rw [hbd]
    exact ((summable_jacobiTheta₂'_term_iff _ _).mpr hτ).norm.mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((hs0.mul_left ‖(r : ℂ)‖).add (hs1.mul_left ‖(M : ℂ)‖))
  have htri : ((r + (M : ℤ) * k : ℤ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2) =
      (r : ℂ) * Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2) +
      (M : ℂ) * ((k : ℂ) * Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)) := by
    push_cast; ring
  rw [htri]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]; exact le_rfl

lemma summable_norm_eMod_cexp {M : ℕ} (_hM : 0 < M) (r : ℤ) {β : ℝ} (hβ : 0 < β) :
    Summable fun u : ℤ => ‖eMod M (r * u) * Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 * (β : ℂ))‖ := by
  have he : ∀ k : ℤ, ‖eMod M k‖ = 1 := fun k => by
    unfold eMod; rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ)).re = 0 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ) =
        (((2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
      simp
    rw [hre, Real.exp_zero]
  have h1 := summable_norm_cexp_shift (M := 1) (by norm_num) 0 hβ
  refine h1.congr fun u => ?_
  simp only [norm_mul, he, one_mul, Nat.cast_one, zero_add]
  congr 2; ring

lemma summable_norm_mul_eMod_cexp {M : ℕ} (_hM : 0 < M) (r : ℤ) {β : ℝ} (hβ : 0 < β) :
    Summable fun u : ℤ =>
      ‖(u : ℂ) * eMod M (r * u) * Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 * (β : ℂ))‖ := by
  have he : ∀ k : ℤ, ‖eMod M k‖ = 1 := fun k => by
    unfold eMod; rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ)).re = 0 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ) =
        (((2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
      simp
    rw [hre, Real.exp_zero]
  have h1 := summable_norm_mul_cexp_shift (M := 1) (by norm_num) 0 hβ
  refine h1.congr fun u => ?_
  simp only [norm_mul, he, mul_one, Nat.cast_one, one_mul, zero_add]
  congr 3; ring

/-- **2D Weighted Coset Poisson Summation** on `(r + Mℤ) × (s + Mℤ)`. -/
lemma poisson2D_coset {M : ℕ} (hM : 0 < M) (r s : ℤ) {α : ℝ} (hα : 0 < α) :
    ∑' p : ℤ × ℤ,
      (((r + (M : ℤ) * p.1 : ℤ) : ℂ) + ((s + (M : ℤ) * p.2 : ℤ) : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) *
          (((r + (M : ℤ) * p.1 : ℤ) : ℂ) ^ 2 + ((s + (M : ℤ) * p.2 : ℤ) : ℂ) ^ 2)) =
    (-Complex.I / ((M : ℂ) ^ 3 * (α : ℂ) ^ 2)) *
      ∑' q : ℤ × ℤ, ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * eMod M (r * q.1 + s * q.2) *
        Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * (α : ℂ))) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hsq : (Real.sqrt α : ℂ) * (Real.sqrt α : ℂ) = (α : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα.le]
  have hβ : 0 < 1 / ((M : ℝ) ^ 2 * α) := by positivity
  -- Split LHS into x-part + I * y-part
  let f1 : ℤ → ℂ := fun k => ((r + (M : ℤ) * k : ℤ) : ℂ) *
    Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)
  let g0 : ℤ → ℂ := fun l =>
    Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((s + (M : ℤ) * l : ℤ) : ℂ) ^ 2)
  let f0 : ℤ → ℂ := fun k =>
    Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((r + (M : ℤ) * k : ℤ) : ℂ) ^ 2)
  let g1 : ℤ → ℂ := fun l => ((s + (M : ℤ) * l : ℤ) : ℂ) *
    Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((s + (M : ℤ) * l : ℤ) : ℂ) ^ 2)
  have hf1 := summable_norm_mul_cexp_shift hM r hα
  have hg0 := summable_norm_cexp_shift hM s hα
  have hf0 := summable_norm_cexp_shift hM r hα
  have hg1 := summable_norm_mul_cexp_shift hM s hα
  have hlhs_split :
      ∑' p : ℤ × ℤ, (((r + (M : ℤ) * p.1 : ℤ) : ℂ) + ((s + (M : ℤ) * p.2 : ℤ) : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) *
          (((r + (M : ℤ) * p.1 : ℤ) : ℂ) ^ 2 + ((s + (M : ℤ) * p.2 : ℤ) : ℂ) ^ 2)) =
      (∑' k : ℤ, f1 k) * (∑' l : ℤ, g0 l) + Complex.I * ((∑' k : ℤ, f0 k) * (∑' l : ℤ, g1 l)) := by
    have hprod1 : (∑' k : ℤ, f1 k) * (∑' l : ℤ, g0 l) = ∑' p : ℤ × ℤ, f1 p.1 * g0 p.2 :=
      tsum_mul_tsum_of_summable_norm hf1 hg0
    have hprod2 : (∑' k : ℤ, f0 k) * (∑' l : ℤ, g1 l) = ∑' p : ℤ × ℤ, f0 p.1 * g1 p.2 :=
      tsum_mul_tsum_of_summable_norm hf0 hg1
    have hs1 : Summable (fun p : ℤ × ℤ => f1 p.1 * g0 p.2) :=
      (hf1.mul_of_nonneg hg0 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
        (fun p => by simp only [f1, g0, norm_mul]; exact le_rfl)
    have hs2 : Summable (fun p : ℤ × ℤ => Complex.I * (f0 p.1 * g1 p.2)) :=
      ((hf0.mul_of_nonneg hg1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
        (fun p => by simp only [f0, g1, norm_mul]; exact le_rfl)).mul_left Complex.I
    rw [hprod1, hprod2, ← tsum_mul_left, ← hs1.tsum_add hs2]
    refine tsum_congr fun p => ?_
    simp only [f1, g0, f0, g1, mul_add, Complex.exp_add]; ring
  rw [hlhs_split]
  -- Apply 1D Poisson to each factor
  rw [poisson1D_odd hM r hα, poisson1D_even hM s hα, poisson1D_even hM r hα, poisson1D_odd hM s hα]
  -- Recombine RHS
  let F1 : ℤ → ℂ := fun u => (u : ℂ) * eMod M (r * u) *
    Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ)))
  let G0 : ℤ → ℂ := fun v => eMod M (s * v) *
    Complex.exp (-(Real.pi : ℂ) * (v : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ)))
  let F0 : ℤ → ℂ := fun u => eMod M (r * u) *
    Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ)))
  let G1 : ℤ → ℂ := fun v => (v : ℂ) * eMod M (s * v) *
    Complex.exp (-(Real.pi : ℂ) * (v : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ)))
  have hF1 : Summable (fun u => ‖F1 u‖) := by
    refine (summable_norm_mul_eMod_cexp hM r hβ).congr fun u => ?_
    simp only [F1]; congr 3; push_cast; ring
  have hG0 : Summable (fun v => ‖G0 v‖) := by
    refine (summable_norm_eMod_cexp hM s hβ).congr fun v => ?_
    simp only [G0]; congr 3; push_cast; ring
  have hF0 : Summable (fun u => ‖F0 u‖) := by
    refine (summable_norm_eMod_cexp hM r hβ).congr fun u => ?_
    simp only [F0]; congr 3; push_cast; ring
  have hG1 : Summable (fun v => ‖G1 v‖) := by
    refine (summable_norm_mul_eMod_cexp hM s hβ).congr fun v => ?_
    simp only [G1]; congr 3; push_cast; ring
  have hcoeff :
      (-Complex.I / ((M : ℂ) ^ 2 * (α : ℂ) * (Real.sqrt α : ℂ))) * (1 / ((M : ℂ) * (Real.sqrt α : ℂ))) =
      -Complex.I / ((M : ℂ) ^ 3 * (α : ℂ) ^ 2) := by
    have hsqrtC : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
    have hsq' : (Real.sqrt α : ℂ) ^ 2 = (α : ℂ) := by rw [sq, hsq]
    field_simp [hMC, hαC, hsqrtC]
    rw [hsq']
  have hprodA : (∑' u, F1 u) * (∑' v, G0 v) = ∑' q : ℤ × ℤ, F1 q.1 * G0 q.2 :=
    tsum_mul_tsum_of_summable_norm hF1 hG0
  have hprodB : (∑' u, F0 u) * (∑' v, G1 v) = ∑' q : ℤ × ℤ, F0 q.1 * G1 q.2 :=
    tsum_mul_tsum_of_summable_norm hF0 hG1
  have hS1 : Summable (fun q : ℤ × ℤ => F1 q.1 * G0 q.2) :=
    (hF1.mul_of_nonneg hG0 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
      (fun q => by simp only [norm_mul]; exact le_rfl)
  have hS2 : Summable (fun q : ℤ × ℤ => Complex.I * (F0 q.1 * G1 q.2)) :=
    ((hF0.mul_of_nonneg hG1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
      (fun q => by simp only [norm_mul]; exact le_rfl)).mul_left Complex.I
  change ((-Complex.I / ((M : ℂ) ^ 2 * (α : ℂ) * (Real.sqrt α : ℂ))) * ∑' u, F1 u) *
        ((1 / ((M : ℂ) * (Real.sqrt α : ℂ))) * ∑' v, G0 v) +
      Complex.I * (((1 / ((M : ℂ) * (Real.sqrt α : ℂ))) * ∑' u, F0 u) *
        ((-Complex.I / ((M : ℂ) ^ 2 * (α : ℂ) * (Real.sqrt α : ℂ))) * ∑' v, G1 v)) = _
  calc ((-Complex.I / ((M : ℂ) ^ 2 * (α : ℂ) * (Real.sqrt α : ℂ))) * ∑' u, F1 u) *
          ((1 / ((M : ℂ) * (Real.sqrt α : ℂ))) * ∑' v, G0 v) +
        Complex.I * (((1 / ((M : ℂ) * (Real.sqrt α : ℂ))) * ∑' u, F0 u) *
          ((-Complex.I / ((M : ℂ) ^ 2 * (α : ℂ) * (Real.sqrt α : ℂ))) * ∑' v, G1 v))
      = (-Complex.I / ((M : ℂ) ^ 3 * (α : ℂ) ^ 2)) *
          ((∑' u, F1 u) * (∑' v, G0 v) + Complex.I * ((∑' u, F0 u) * (∑' v, G1 v))) := by
        rw [← hcoeff]; ring
    _ = (-Complex.I / ((M : ℂ) ^ 3 * (α : ℂ) ^ 2)) *
          ∑' q : ℤ × ℤ, (F1 q.1 * G0 q.2 + Complex.I * (F0 q.1 * G1 q.2)) := by
        rw [hprodA, hprodB, ← tsum_mul_left, ← hS1.tsum_add hS2]
    _ = _ := by
        congr 1; refine tsum_congr fun q => ?_
        simp only [F1, G0, F0, G1, eMod_add]
        have hexp : Complex.exp (-(Real.pi : ℂ) * (q.1 : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) *
              Complex.exp (-(Real.pi : ℂ) * (q.2 : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) =
            Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * (α : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc (q.1 : ℂ) * eMod M (r * q.1) *
                Complex.exp (-(Real.pi : ℂ) * (q.1 : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) *
              (eMod M (s * q.2) *
                Complex.exp (-(Real.pi : ℂ) * (q.2 : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ)))) +
            Complex.I * (eMod M (r * q.1) *
                Complex.exp (-(Real.pi : ℂ) * (q.1 : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) *
              ((q.2 : ℂ) * eMod M (s * q.2) *
                Complex.exp (-(Real.pi : ℂ) * (q.2 : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ)))))
            = ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * (eMod M (r * q.1) * eMod M (s * q.2)) *
                (Complex.exp (-(Real.pi : ℂ) * (q.1 : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ))) *
                  Complex.exp (-(Real.pi : ℂ) * (q.2 : ℂ) ^ 2 / ((M : ℂ) ^ 2 * (α : ℂ)))) := by ring
          _ = _ := by rw [hexp]

end CongruentNumbers
