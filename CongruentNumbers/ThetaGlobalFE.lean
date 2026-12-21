import CongruentNumbers.ThetaFuncEq
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Global theta transformation

`chiN_add_mul` gives the periodicity needed for the coset decomposition.
`thetaN_functional_equation` proves the transformation law for positive
squarefree `n` and real `t > 0`, with sign `rootSign n`.

`MellinMain` establishes the estimates and integrability used in the Mellin argument.
-/

namespace CongruentNumbers

open Complex Real

/-- Periodicity of `chiN n` under shifts by `4 * m` (where `m = n` if `n` odd, `n / 2` if `n` even). -/
lemma chiN_add_mul {n m : ℕ} (hm : m = if n % 2 = 1 then n else n / 2)
    (a b k l : ℤ) :
    chiN n (a + (4 * m : ℕ) * k) (b + (4 * m : ℕ) * l) = chiN n a b := by
  unfold chiN
  split_ifs with hodd
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hodd))] at hm
    subst hm
    have h1 : chi2Odd (a + (4 * m : ℕ) * k) (b + (4 * m : ℕ) * l) = chi2Odd a b := by
      rw [← chi2Odd_periodic (a + _), ← chi2Odd_periodic a]
      have ha : (a + (4 * m : ℕ) * k) % 4 = a % 4 := by
        rw [show ((4 * m : ℕ) : ℤ) * k = 4 * ((m : ℤ) * k) by push_cast; ring]
        exact Int.add_mul_emod_self_left a 4 _
      have hb : (b + (4 * m : ℕ) * l) % 4 = b % 4 := by
        rw [show ((4 * m : ℕ) : ℤ) * l = 4 * ((m : ℤ) * l) by push_cast; ring]
        exact Int.add_mul_emod_self_left b 4 _
      rw [ha, hb]
    have h2 : jacobiSym ((a + (4 * m : ℕ) * k) ^ 2 + (b + (4 * m : ℕ) * l) ^ 2) m =
        jacobiSym (a ^ 2 + b ^ 2) m := by
      apply jacobiSym_modEq_left
      refine ⟨4 * k * (2 * a + 4 * m * k) + 4 * l * (2 * b + 4 * m * l), ?_⟩
      push_cast; ring
    rw [h1, h2]
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hodd h))] at hm
    have h1 : chi2Even (a + (4 * m : ℕ) * k) (b + (4 * m : ℕ) * l) = chi2Even a b := by
      rw [← chi2Even_periodic (a + _), ← chi2Even_periodic a]
      have ha : (a + (4 * m : ℕ) * k) % 4 = a % 4 := by
        rw [show ((4 * m : ℕ) : ℤ) * k = 4 * ((m : ℤ) * k) by push_cast; ring]
        exact Int.add_mul_emod_self_left a 4 _
      have hb : (b + (4 * m : ℕ) * l) % 4 = b % 4 := by
        rw [show ((4 * m : ℕ) : ℤ) * l = 4 * ((m : ℤ) * l) by push_cast; ring]
        exact Int.add_mul_emod_self_left b 4 _
      rw [ha, hb]
    have h2 : jacobiSym ((a + (4 * m : ℕ) * k) ^ 2 + (b + (4 * m : ℕ) * l) ^ 2) (n / 2) =
        jacobiSym (a ^ 2 + b ^ 2) (n / 2) := by
      rw [← hm]
      apply jacobiSym_modEq_left
      refine ⟨4 * k * (2 * a + 4 * m * k) + 4 * l * (2 * b + 4 * m * l), ?_⟩
      push_cast; ring
    rw [h1, h2]

private lemma norm_chiN_le_one (n : ℕ) (a b : ℤ) : ‖chiN n a b‖ ≤ 1 := by
  have hu : ‖unitPrimary a b‖ ≤ 1 := by
    unfold unitPrimary; split_ifs <;> simp
  have hj : ∀ (x : ℤ) (m : ℕ), ‖(jacobiSym x m : ℂ)‖ ≤ 1 := fun x m => by
    rcases jacobiSym.trichotomy x m with h | h | h <;> rw [h] <;> simp
  have hmul_le : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun x y hx hy => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg y) hx).trans hy
  unfold chiN chi2Odd chi2Even
  by_cases hodd : n % 2 = 1
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hodd))]
    exact hmul_le _ _ hu (hj _ _)
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hodd h))]
    have h2 : ‖(if (a ^ 2 + b ^ 2) % 8 = 1 then (1 : ℂ) else -1)‖ ≤ 1 := by split_ifs <;> simp
    exact hmul_le _ _ (hmul_le _ _ h2 hu) (hj _ _)

/-- Summability of the weighted 2D Gaussian term for any `α > 0`. -/
lemma summable_norm_weighted2D {α : ℝ} (hα : 0 < α) :
    Summable fun p : ℤ × ℤ =>
      ‖((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))‖ := by
  have h1 := summable_norm_mul_cexp_shift (M := 1) (by norm_num) 0 hα
  have h0 := summable_norm_cexp_shift (M := 1) (by norm_num) 0 hα
  have hp1 := h1.mul_of_nonneg h0 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hp2 := h0.mul_of_nonneg h1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hp1.add hp2)
  have hsplit : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) =
      ((p.1 : ℂ) * Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * (p.1 : ℂ) ^ 2)) *
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * (p.2 : ℂ) ^ 2) +
      Complex.I * (Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * (p.1 : ℂ) ^ 2) *
        ((p.2 : ℂ) * Complex.exp (-(Real.pi : ℂ) * (α : ℂ) * (p.2 : ℂ) ^ 2))) := by
    rw [mul_add, Complex.exp_add]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul, Nat.cast_one, one_mul, zero_add]
  exact le_rfl

/-- Splitting a `tsum` over `ℤ × ℤ` into `M × M` cosets `(r + M * k, s + M * l)`. -/
lemma tsum_int_prod_coset {M : ℕ} (hM : 0 < M) (F : ℤ × ℤ → ℂ)
    (hF : Summable fun p => ‖F p‖) :
    ∑' p : ℤ × ℤ, F p =
      ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
        ∑' q : ℤ × ℤ, F ((r : ℤ) + (M : ℤ) * q.1, (s : ℤ) + (M : ℤ) * q.2) := by
  have hM0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr hM
  let e1 : (Fin M × ℤ) ≃ ℤ :=
    { toFun := fun x => (x.1.val : ℤ) + (M : ℤ) * x.2
      invFun := fun n => (⟨(n % (M : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos n hMpos
        have hnn := Int.emod_nonneg n hM0
        omega⟩, n / (M : ℤ))
      left_inv := fun ⟨⟨r, hr⟩, k⟩ => by
        ext
        · dsimp
          have hmod : ((r : ℤ) + (M : ℤ) * k) % (M : ℤ) = (r : ℤ) := by
            rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod]; omega
        · dsimp
          rw [Int.add_mul_ediv_left _ _ hM0, Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      right_inv := fun n => by
        dsimp
        have hnn := Int.emod_nonneg n hM0
        have h1 : ((n % (M : ℤ)).toNat : ℤ) = n % (M : ℤ) := Int.toNat_of_nonneg hnn
        rw [h1]
        exact Int.emod_add_mul_ediv n (M : ℤ) }
  let e2 : ((Fin M × Fin M) × (ℤ × ℤ)) ≃ (ℤ × ℤ) :=
    { toFun := fun x => (e1 (x.1.1, x.2.1), e1 (x.1.2, x.2.2))
      invFun := fun p => (((e1.symm p.1).1, (e1.symm p.2).1), ((e1.symm p.1).2, (e1.symm p.2).2))
      left_inv := fun ⟨⟨r, s⟩, ⟨k, l⟩⟩ => by
        ext <;> simp
      right_inv := fun ⟨a, b⟩ => by
        ext
        · exact e1.right_inv a
        · exact e1.right_inv b }
  rw [← Equiv.tsum_eq e2]
  have hsum_e2 : Summable (fun x : (Fin M × Fin M) × (ℤ × ℤ) => F (e2 x)) :=
    e2.summable_iff.mpr hF.of_norm
  rw [hsum_e2.tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  simp only [e2, e1, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => ∑ s : Fin M,
    ∑' q : ℤ × ℤ, F ((r : ℤ) + (M : ℤ) * q.1, (s.val : ℤ) + (M : ℤ) * q.2))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ =>
    ∑' q : ℤ × ℤ, F ((r : ℤ) + (M : ℤ) * q.1, (s : ℤ) + (M : ℤ) * q.2))]

lemma rootSign_sq (n : ℕ) : rootSign n * rootSign n = 1 := by
  unfold rootSign; split_ifs <;> norm_num

/-- **Global Functional Equation for `Θ_n(t)`**:
for every squarefree `n > 0` and every `t > 0`,
`thetaN n (1 / t) = rootSign n * (t : ℂ) ^ 2 * thetaN n t`. -/
theorem thetaN_functional_equation {n : ℕ} (hn_pos : 0 < n) (hn_sq : Squarefree n)
    {t : ℝ} (ht : 0 < t) :
    thetaN n (1 / t) = rootSign n * (t : ℂ) ^ 2 * thetaN n t := by
  have hCpos : 0 < scaleC n := scaleC_pos hn_pos
  have hα : 0 < t / scaleC n := div_pos ht hCpos
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  -- Set m = n (if odd) or n/2 (if even), M = 4 * m
  set m : ℕ := if n % 2 = 1 then n else n / 2
  have hm_odd : Odd m := by
    by_cases hodd : n % 2 = 1
    · simp only [m, ite_eq_left_iff.mpr (fun h => False.elim (h hodd))]
      exact Nat.odd_iff.mpr hodd
    · simp only [m, ite_eq_right_iff.mpr (fun h => False.elim (hodd h))]
      have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      have hn_eq : n = 2 * (n / 2) := (Nat.mul_div_cancel' h2dvd).symm
      rcases Nat.even_or_odd (n / 2) with ⟨k, hk⟩ | ho
      · exfalso
        have h4 : 2 * 2 ∣ n := ⟨k, by omega⟩
        exact (by norm_num : ¬ IsUnit (2 : ℕ)) (hn_sq 2 h4)
      · exact ho
  have hm_sq : Squarefree m := by
    by_cases hodd : n % 2 = 1
    · simp only [m, ite_eq_left_iff.mpr (fun h => False.elim (h hodd))]; exact hn_sq
    · simp only [m, ite_eq_right_iff.mpr (fun h => False.elim (hodd h))]
      have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      exact hn_sq.squarefree_of_dvd ⟨2, by rw [mul_comm, Nat.mul_div_cancel' h2dvd]⟩
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0] at hm_odd; exact Nat.not_odd_zero hm_odd
  set M : ℕ := 4 * m
  have hM_pos : 0 < M := by positivity
  -- Summability of thetaN n t term
  have hsum_t : Summable fun p : ℤ × ℤ =>
      ‖chiN n p.1 p.2 * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ) / (scaleC n : ℂ))‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (summable_norm_weighted2D hα)
    have h1 : chiN n p.1 p.2 * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ) / (scaleC n : ℂ)) =
        chiN n p.1 p.2 * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) * ((t / scaleC n : ℝ) : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))) := by
      have hexp : -(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ) / (scaleC n : ℂ) =
          -(Real.pi : ℂ) * ((t / scaleC n : ℝ) : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) := by
        push_cast; ring
      rw [hexp, mul_assoc]
    rw [h1, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_chiN_le_one n p.1 p.2)
  -- Express thetaN n t via coset Poisson summation
  have hcoset : thetaN n t =
      (1 / 4 : ℂ) * (-Complex.I / ((M : ℂ) ^ 3 * ((t / scaleC n : ℝ) : ℂ) ^ 2)) *
      ∑' q : ℤ × ℤ,
        (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, chiN n r s * eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2)) *
        ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))) := by
    unfold thetaN
    rw [tsum_int_prod_coset hM_pos _ hsum_t]
    have hinner : ∀ r s : ℕ,
        ∑' q : ℤ × ℤ, chiN n ((r : ℤ) + (M : ℤ) * q.1) ((s : ℤ) + (M : ℤ) * q.2) *
          ((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℂ) + (((s : ℤ) + (M : ℤ) * q.2 : ℤ) : ℂ) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) *
            (((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℝ) ^ 2 + (((s : ℤ) + (M : ℤ) * q.2 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) *
            (t : ℂ) / (scaleC n : ℂ)) =
        (-Complex.I / ((M : ℂ) ^ 3 * ((t / scaleC n : ℝ) : ℂ) ^ 2)) *
          ∑' q : ℤ × ℤ, chiN n r s * eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2) *
            ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))) := by
      intro r s
      have hper : ∀ q : ℤ × ℤ, chiN n ((r : ℤ) + (M : ℤ) * q.1) ((s : ℤ) + (M : ℤ) * q.2) = chiN n r s :=
        fun q => chiN_add_mul rfl r s q.1 q.2
      simp_rw [hper]
      have hfactor : ∀ q : ℤ × ℤ,
          chiN n r s *
            ((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℂ) + (((s : ℤ) + (M : ℤ) * q.2 : ℤ) : ℂ) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) *
              (((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℝ) ^ 2 + (((s : ℤ) + (M : ℤ) * q.2 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) *
              (t : ℂ) / (scaleC n : ℂ)) =
          chiN n r s *
            (((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℂ) + (((s : ℤ) + (M : ℤ) * q.2 : ℤ) : ℂ) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) * ((t / scaleC n : ℝ) : ℂ) *
              ((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℂ) ^ 2 + (((s : ℤ) + (M : ℤ) * q.2 : ℤ) : ℂ) ^ 2))) := by
        intro q
        have hexp : -(Real.pi : ℂ) *
              (((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℝ) ^ 2 + (((s : ℤ) + (M : ℤ) * q.2 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) *
              (t : ℂ) / (scaleC n : ℂ) =
            -(Real.pi : ℂ) * ((t / scaleC n : ℝ) : ℂ) *
              ((((r : ℤ) + (M : ℤ) * q.1 : ℤ) : ℂ) ^ 2 + (((s : ℤ) + (M : ℤ) * q.2 : ℤ) : ℂ) ^ 2) := by
          push_cast; ring
        rw [hexp, mul_assoc]
      simp_rw [hfactor, tsum_mul_left]
      rw [poisson2D_coset hM_pos r s hα]
      rw [← mul_assoc, mul_comm (chiN n r s), mul_assoc, ← tsum_mul_left]
      congr 1; refine tsum_congr fun q => by ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hβ : 0 < 1 / ((M : ℝ) ^ 2 * (t / scaleC n)) := by positivity
    have hsum_q : ∀ r s : ℕ, Summable fun q : ℤ × ℤ =>
        chiN n r s * eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2) *
          ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))) := by
      intro r s
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) (summable_norm_weighted2D hβ)
      have he : ‖eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2)‖ = 1 := by
        unfold eMod; rw [Complex.norm_exp]
        have hre : (2 * (Real.pi : ℂ) * Complex.I * (((r : ℤ) * q.1 + (s : ℤ) * q.2 : ℤ) : ℂ) / (M : ℂ)).re = 0 := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (((r : ℤ) * q.1 + (s : ℤ) * q.2 : ℤ) : ℂ) / (M : ℂ) =
            (((2 * Real.pi * ((r : ℝ) * (q.1 : ℝ) + (s : ℝ) * (q.2 : ℝ)) / (M : ℝ) : ℝ) : ℂ)) * Complex.I by
              push_cast; ring]
          simp
        rw [hre, Real.exp_zero]
      have harg : -(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ)) =
          -(Real.pi : ℂ) * ((1 / ((M : ℝ) ^ 2 * (t / scaleC n)) : ℝ) : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) := by
        push_cast; ring
      rw [harg, norm_mul, norm_mul, norm_mul, he, mul_one, mul_assoc, ← norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_chiN_le_one n r s)
    have hswap :
        ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
          ∑' q : ℤ × ℤ, chiN n r s * eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2) *
            ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))) =
        ∑' q : ℤ × ℤ,
          (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, chiN n r s * eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2)) *
          ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))) := by
      have h1 : ∀ r ∈ Finset.range M,
          ∑ s ∈ Finset.range M, ∑' q : ℤ × ℤ,
            chiN n r s * eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2) *
              ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
              Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))) =
          ∑' q : ℤ × ℤ, ∑ s ∈ Finset.range M,
            chiN n r s * eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2) *
              ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
              Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))) :=
        fun r _ => (Summable.tsum_finsetSum fun s _ => hsum_q r s).symm
      rw [Finset.sum_congr rfl h1]
      rw [← Summable.tsum_finsetSum (fun r _ => summable_sum fun s _ => hsum_q r s)]
      refine tsum_congr fun q => ?_
      simp_rw [Finset.sum_mul]
    rw [hswap, mul_assoc]
  -- Now evaluate the finite DFT in the even and odd cases!
  have hfe_inv : thetaN n t = (rootSign n / (t : ℂ) ^ 2) * thetaN n (1 / t) := by
    rw [hcoset]
    by_cases hodd : n % 2 = 1
    · -- Odd case: n = m, M = 4 * m, scaleC n = 2 * √2 * m
      have hm_eq : m = n := by simp [m, hodd]
      have hscale : scaleC n = 2 * Real.sqrt 2 * (m : ℝ) := by unfold scaleC; rw [ite_eq_left_iff.mpr (fun h => False.elim (h hodd)), hm_eq]
      have hdft : ∀ q : ℤ × ℤ,
          ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, chiN n r s * eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2) =
          if (q.1 + q.2) % 2 = 0 then
            4 * (m : ℂ) * (1 + Complex.I) * rootSign n * chiN n ((q.1 + q.2) / 2) ((q.2 - q.1) / 2)
          else 0 := fun q => by
        rw [← hm_eq]; exact dft2D_chiN_odd hm_odd hm_sq q.1 q.2
      simp_rw [hdft]
      -- Re-index even-parity lattice {(u, v) : (u + v) % 2 = 0} via (a, b) ↦ (a - b, a + b)
      let f_emb : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 - p.2, p.1 + p.2)
      have hinj : Function.Injective f_emb := fun p₁ p₂ h => by
        simp only [f_emb, Prod.mk.injEq] at h; ext <;> omega
      have htsum_sub :
          ∑' q : ℤ × ℤ,
            (if (q.1 + q.2) % 2 = 0 then
              4 * (m : ℂ) * (1 + Complex.I) * rootSign n * chiN n ((q.1 + q.2) / 2) ((q.2 - q.1) / 2)
            else 0) * ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))) =
          ∑' p : ℤ × ℤ,
            (4 * (m : ℂ) * (1 + Complex.I) * (1 + Complex.I) * rootSign n) *
            (chiN n p.1 p.2 * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
              Complex.exp (-(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 / t : ℝ) : ℂ) / (scaleC n : ℂ))) := by
        rw [← Function.Injective.tsum_eq hinj (f := fun q : ℤ × ℤ =>
            (if (q.1 + q.2) % 2 = 0 then
              4 * (m : ℂ) * (1 + Complex.I) * rootSign n * chiN n ((q.1 + q.2) / 2) ((q.2 - q.1) / 2)
            else 0) * ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))))]
        · refine tsum_congr fun p => ?_
          have hev : ((p.1 - p.2) + (p.1 + p.2)) % 2 = 0 := by omega
          have h1 : ((p.1 - p.2) + (p.1 + p.2)) / 2 = p.1 := by omega
          have h2 : ((p.1 + p.2) - (p.1 - p.2)) / 2 = p.2 := by omega
          simp only [f_emb, ite_eq_left_iff.mpr (fun h => False.elim (h hev)), h1, h2]
          have hrot : (((p.1 - p.2 : ℤ) : ℂ) + ((p.1 + p.2 : ℤ) : ℂ) * Complex.I) =
              (1 + Complex.I) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
            push_cast; linear_combination -(p.2 : ℂ) * Complex.I_sq
          have hexp :
              -(Real.pi : ℂ) * (((p.1 - p.2 : ℤ) : ℂ) ^ 2 + ((p.1 + p.2 : ℤ) : ℂ) ^ 2) /
                ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ)) =
              -(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 / t : ℝ) : ℂ) / (scaleC n : ℂ) := by
            have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
            have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
              rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
            have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
            simp only [M, hscale]; push_cast
            field_simp [hmC, htC, hsqrt2_ne]
            ring_nf; simp [hsqrt2_sq]; ring
          rw [hrot, hexp]; ring
        · intro q hq
          rw [Function.mem_support] at hq
          have hev : (q.1 + q.2) % 2 = 0 := by
            by_contra hodd_q
            exact hq (by simp [hodd_q])
          exact ⟨((q.1 + q.2) / 2, (q.2 - q.1) / 2), by ext <;> dsimp [f_emb] <;> omega⟩
      rw [htsum_sub, tsum_mul_left]
      unfold thetaN
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hpref :
          (1 / 4 : ℂ) * (-Complex.I / ((M : ℂ) ^ 3 * ((t / scaleC n : ℝ) : ℂ) ^ 2)) *
            (4 * (m : ℂ) * (1 + Complex.I) * (1 + Complex.I) * rootSign n) =
          (rootSign n / (t : ℂ) ^ 2) * (1 / 4 : ℂ) := by
        simp only [M, hscale]; push_cast
        have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hmC, htC, hsqrt2_ne]
        ring_nf
        have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        simp [Complex.I_sq, hI3, hsqrt2_sq]
        ring
      rw [← mul_assoc, hpref, mul_assoc]
    · -- Even case: n = 2 * m, M = 4 * m = scaleC n
      have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      have hn_eq : n = 2 * m := by
        simp only [m, ite_eq_right_iff.mpr (fun h => False.elim (hodd h))]
        exact (Nat.mul_div_cancel' h2dvd).symm
      have hscale : scaleC n = (M : ℝ) := by
        unfold scaleC
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hodd h)), hn_eq]
        simp only [M]; push_cast; ring
      have hdft : ∀ q : ℤ × ℤ,
          ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, chiN n r s * eMod M ((r : ℤ) * q.1 + (s : ℤ) * q.2) =
          4 * Complex.I * (m : ℂ) * rootSign n * chiN n q.1 q.2 := fun q => by
        rw [hn_eq]; exact dft2D_chiN_even hm_odd hm_sq q.1 q.2
      simp_rw [hdft]
      have hrew :
          ∑' q : ℤ × ℤ,
            (4 * Complex.I * (m : ℂ) * rootSign n * chiN n q.1 q.2) *
            ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ))) =
          (4 * Complex.I * (m : ℂ) * rootSign n) *
            ∑' q : ℤ × ℤ, chiN n q.1 q.2 * ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) *
              Complex.exp (-(Real.pi : ℂ) * (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 / t : ℝ) : ℂ) / (scaleC n : ℂ)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun q => ?_
        have hexp : -(Real.pi : ℂ) * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) / ((M : ℂ) ^ 2 * ((t / scaleC n : ℝ) : ℂ)) =
            -(Real.pi : ℂ) * (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 / t : ℝ) : ℂ) / (scaleC n : ℂ) := by
          have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
          rw [hscale]; push_cast; field_simp [hMC, htC]
        rw [hexp]; ring
      rw [hrew]
      unfold thetaN
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hpref :
          (1 / 4 : ℂ) * (-Complex.I / ((M : ℂ) ^ 3 * ((t / scaleC n : ℝ) : ℂ) ^ 2)) *
            (4 * Complex.I * (m : ℂ) * rootSign n) =
          (rootSign n / (t : ℂ) ^ 2) * (1 / 4 : ℂ) := by
        rw [hscale]; simp only [M]; push_cast
        field_simp [hmC, htC]
        ring_nf; simp [Complex.I_sq]
      rw [← mul_assoc, hpref, mul_assoc]
  -- Invert hfe_inv using rootSign_sq
  have h1 := congrArg (fun z => rootSign n * (t : ℂ) ^ 2 * z) hfe_inv
  calc thetaN n (1 / t)
      = (rootSign n * rootSign n) * (((t : ℂ) ^ 2 / (t : ℂ) ^ 2) * thetaN n (1 / t)) := by
          rw [rootSign_sq, div_self (pow_ne_zero 2 htC)]; ring
    _ = rootSign n * (t : ℂ) ^ 2 * ((rootSign n / (t : ℂ) ^ 2) * thetaN n (1 / t)) := by ring
    _ = rootSign n * (t : ℂ) ^ 2 * thetaN n t := h1.symm

end CongruentNumbers
