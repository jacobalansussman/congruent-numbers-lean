import CongruentNumbers.Algebraic
import CongruentNumbers.EulerMatch
import CongruentNumbers.ThetaGlobalFE
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Asymptotics.ExpGrowth

/-!
# Mellin transform, central vanishing in the negative-sign classes and conditional theorem

Connects `ThetaGlobalFE` (`Θ_n(1/t) = rootSign(n) * t² * Θ_n(t)`) and `EulerMatch`
(`heckeCoeff n k = (congruentCurve n).LFunction k`) via Mathlib's `WeakFEPair` and `hasSum_mellin`
to prove the **Main Theorem**:

> Every squarefree positive integer `n ≡ 5, 6, 7 (mod 8)` is a congruent number,
> assuming `WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve n)`.
-/

namespace CongruentNumbers

open Complex Real Filter Set MeasureTheory

/-- Grouping `thetaN n t` by Gaussian norm `k = a² + b²` gives the Dirichlet-type exponential sum. -/
lemma thetaN_hasSum_nat {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => heckeCoeff n k * (Real.exp (-(Real.pi * (k : ℝ) / scaleC n) * t) : ℂ))
      (thetaN n t) := by
  have hCpos : 0 < scaleC n := scaleC_pos hn
  have hα : 0 < t / scaleC n := div_pos ht hCpos
  let F : ℤ × ℤ → ℂ := fun p =>
    (1 / 4 : ℂ) * (chiN n p.1 p.2 * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
      Complex.exp (-(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ) / (scaleC n : ℂ)))
  have hF_summ : Summable F := by
    refine Summable.of_norm ?_
    have h1 : Summable fun p : ℤ × ℤ =>
        ‖chiN n p.1 p.2 * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ) / (scaleC n : ℂ))‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (summable_norm_weighted2D hα)
      have hrew : chiN n p.1 p.2 * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ) / (scaleC n : ℂ)) =
          chiN n p.1 p.2 * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) * ((t / scaleC n : ℝ) : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))) := by
        have hexp : -(Real.pi : ℂ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ) / (scaleC n : ℂ) =
            -(Real.pi : ℂ) * ((t / scaleC n : ℝ) : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) := by
          push_cast; ring
        rw [hexp, mul_assoc]
      rw [hrew, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_chiN_le_one n p.1 p.2)
    simpa only [F, norm_mul] using h1.mul_left ‖(1 / 4 : ℂ)‖
  have htheta_eq : thetaN n t = ∑' p : ℤ × ℤ, F p := by
    unfold thetaN F; rw [tsum_mul_left]
  let g : ℤ × ℤ → ℕ := fun p => (p.1 ^ 2 + p.2 ^ 2).toNat
  let e : (Σ k : ℕ, {p : ℤ × ℤ // g p = k}) ≃ ℤ × ℤ :=
    Equiv.sigmaFiberEquiv g
  have hsigma : HasSum (fun x : Σ k : ℕ, {p : ℤ × ℤ // g p = k} => F (e x)) (thetaN n t) := by
    rw [htheta_eq]
    exact (e.hasSum_iff).mpr hF_summ.hasSum
  have hfiber : ∀ k : ℕ,
      HasSum (fun p : {p : ℤ × ℤ // g p = k} => F (e ⟨k, p⟩))
        (heckeCoeff n k * (Real.exp (-(Real.pi * (k : ℝ) / scaleC n) * t) : ℂ)) := by
    intro k
    let e_k : {p : ℤ × ℤ // g p = k} ≃ {z : GaussianInt // z ∈ gNormSet k} :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨⟨a, b⟩, mem_gNormSet.mpr h⟩
        invFun := fun ⟨z, hz⟩ => ⟨(z.re, z.im), mem_gNormSet.mp hz⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hfin : Fintype {p : ℤ × ℤ // g p = k} := Fintype.ofEquiv _ e_k.symm
    convert hasSum_fintype (fun p : {p : ℤ × ℤ // g p = k} => F (e ⟨k, p⟩)) using 1
    rw [Fintype.sum_equiv e_k _ (fun z : {z : GaussianInt // z ∈ gNormSet k} =>
        (1 / 4 : ℂ) * psiN n z.1 * (Real.exp (-(Real.pi * (k : ℝ) / scaleC n) * t) : ℂ))]
    · rw [Finset.univ_eq_attach, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_attach]
      rfl
    · rintro ⟨⟨a, b⟩, h⟩
      dsimp only [e, e_k, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, F, psiN, gToC]
      have hsq : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 : ℝ) = (k : ℝ) := by
        have h1 : a ^ 2 + b ^ 2 = (k : ℤ) := by
          have : (a ^ 2 + b ^ 2).toNat = k := h
          have hnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
          omega
        exact_mod_cast h1
      rw [hsq, Complex.ofReal_exp, ← mul_assoc]
      congr 2; push_cast; ring
  exact hsigma.sigma hfiber

/-- Helper: `∑' k : ℕ, (2 * k + 1) ^ 2 * k * exp (-a * k)` is summable for any `a > 0`. -/
lemma summable_poly_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℕ => (2 * (k : ℝ) + 1) ^ 2 * (k : ℝ) * Real.exp (-a * (k : ℝ)) := by
  have h1 : ∀ k : ℕ, (2 * (k : ℝ) + 1) ^ 2 * (k : ℝ) * Real.exp (-a * (k : ℝ)) ≤
      9 * ((k : ℝ) ^ 3 * Real.exp (-a * (k : ℝ))) := by
    intro k
    rcases k with _ | k
    · simp
    · have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hle : (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ 9 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
        calc (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * ((k + 1 : ℕ) : ℝ)
            ≤ (3 * ((k + 1 : ℕ) : ℝ)) ^ 2 * ((k + 1 : ℕ) : ℝ) := by gcongr; linarith
          _ = 9 * ((k + 1 : ℕ) : ℝ) ^ 3 := by ring
      calc (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-a * ((k + 1 : ℕ) : ℝ))
          ≤ 9 * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-a * ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
        _ = 9 * (((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-a * ((k + 1 : ℕ) : ℝ))) := by ring
  have hsumm3 : Summable fun k : ℕ => ((k : ℝ) ^ 3 * Real.exp (-a * (k : ℝ))) := by
    have hgeom : Summable fun k : ℕ => (Real.exp (-(a / 2))) ^ k :=
      summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
    have hlim := isLittleO_pow_exp_pos_mul_atTop 3 (half_pos ha)
    have hev := (hlim.bound (show (0 : ℝ) < 1 by norm_num)).and (eventually_ge_atTop (0 : ℝ))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => (Real.exp (-(a / 2))) ^ k) hgeom ?_
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil N, fun k hk => ?_⟩
    have hkN : N ≤ (k : ℝ) := (Nat.le_ceil N).trans (by exact_mod_cast hk)
    have hbd := (hN (k : ℝ) hkN).1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul] at hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbd ⊢
    have hexp_split : Real.exp (-a * (k : ℝ)) = Real.exp (-(a / 2) * (k : ℝ)) * Real.exp (-(a / 2) * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, ← mul_assoc, ← Real.exp_nat_mul]
    have hle1 : (k : ℝ) ^ 3 * Real.exp (-(a / 2) * (k : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hbd (Real.exp_nonneg (-(a / 2) * (k : ℝ)))
      rwa [← Real.exp_add, show a / 2 * (k : ℝ) + -(a / 2) * (k : ℝ) = 0 by ring, Real.exp_zero] at this
    calc (k : ℝ) ^ 3 * Real.exp (-(a / 2) * (k : ℝ)) * Real.exp (-(a / 2) * (k : ℝ))
        ≤ 1 * Real.exp (-(a / 2) * (k : ℝ)) := by gcongr
      _ = Real.exp ((k : ℝ) * -(a / 2)) := by rw [one_mul]; congr 1; ring
  exact Summable.of_nonneg_of_le (fun _ => by positivity) h1 (hsumm3.mul_left 9)

/-- Rapid exponential decay of `thetaN n t` as `t → +∞`. -/
lemma thetaN_isBigO_rpow {n : ℕ} (hn : 0 < n) (r : ℝ) :
    (fun t : ℝ => thetaN n t - 0) =O[atTop] (· ^ r) := by
  simp only [sub_zero]
  set c : ℝ := Real.pi / scaleC n
  have hc : 0 < c := div_pos Real.pi_pos (scaleC_pos hn)
  let K : ℝ := ∑' k : ℕ, (2 * (k : ℝ) + 1) ^ 2 * (k : ℝ) * Real.exp (-(c / 2) * (k : ℝ))
  have hK_summ := summable_poly_mul_exp_neg (a := c / 2) (half_pos hc)
  have hbound : ∀ t : ℝ, 1 ≤ t → ‖thetaN n t‖ ≤ K * Real.exp (-(c / 2) * t) := by
    intro t ht
    have hhs := thetaN_hasSum_nat hn (lt_of_lt_of_le zero_lt_one ht)
    rw [← hhs.tsum_eq]
    have hterm : ∀ k : ℕ,
        ‖heckeCoeff n k * (Real.exp (-(Real.pi * (k : ℝ) / scaleC n) * t) : ℂ)‖ ≤
        Real.exp (-(c / 2) * t) * ((2 * (k : ℝ) + 1) ^ 2 * (k : ℝ) * Real.exp (-(c / 2) * (k : ℝ))) := by
      intro k
      rcases k with _ | k
      · simp [heckeCoeff_zero]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        have hexp_le : Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / scaleC n) * t) ≤
            Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hmul : Real.pi * ((k + 1 : ℕ) : ℝ) / scaleC n = c * ((k + 1 : ℕ) : ℝ) := by
            simp only [c]; ring
          rw [hmul]
          have hprod : 0 ≤ (t - 1) * (((k + 1 : ℕ) : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
          have hprod2 : 0 ≤ c * ((t - 1) * (((k + 1 : ℕ) : ℝ) - 1)) := mul_nonneg hc.le hprod
          have hsum : 0 ≤ (c / 2) * (t * ((k + 1 : ℕ) : ℝ) - t - ((k + 1 : ℕ) : ℝ) + 1) := by nlinarith
          nlinarith
        calc ‖heckeCoeff n (k + 1)‖ * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) / scaleC n) * t)
            ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * ((k + 1 : ℕ) : ℝ) *
                (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * ((k + 1 : ℕ) : ℝ))) := by
              gcongr; exact norm_heckeCoeff_le n (k + 1)
          _ = _ := by ring
    calc ‖∑' k : ℕ, heckeCoeff n k * (Real.exp (-(Real.pi * (k : ℝ) / scaleC n) * t) : ℂ)‖
        ≤ ∑' k : ℕ, ‖heckeCoeff n k * (Real.exp (-(Real.pi * (k : ℝ) / scaleC n) * t) : ℂ)‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hK_summ.mul_left _))
      _ ≤ ∑' k : ℕ, Real.exp (-(c / 2) * t) * ((2 * (k : ℝ) + 1) ^ 2 * (k : ℝ) * Real.exp (-(c / 2) * (k : ℝ))) :=
          Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hK_summ.mul_left _))
            (hK_summ.mul_left _)
      _ = K * Real.exp (-(c / 2) * t) := by rw [tsum_mul_left, mul_comm]
  have h1 : thetaN n =O[atTop] (fun t : ℝ => Real.exp (-(c / 2) * t)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max K 1, Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (hbound t ht).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.exp_nonneg _))
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (half_pos hc) r).isBigO

/-- `thetaN n` is continuous on `(0, ∞)`, hence locally integrable on `(0, ∞)`. -/
lemma thetaN_locallyIntegrableOn {n : ℕ} (hn : 0 < n) :
    LocallyIntegrableOn (thetaN n) (Ioi 0) := by
  set c : ℝ := Real.pi / scaleC n
  have hc : 0 < c := div_pos Real.pi_pos (scaleC_pos hn)
  have hcont : ContinuousOn (thetaN n) (Ioi 0) := by
    intro t ht
    have hδ : 0 < t / 2 := half_pos ht
    have hcont_ici : ContinuousOn (thetaN n) (Ici (t / 2)) := by
      have heq : EqOn (thetaN n)
          (fun x => ∑' k : ℕ, heckeCoeff n k * (Real.exp (-(Real.pi * (k : ℝ) / scaleC n) * x) : ℂ))
          (Ici (t / 2)) := fun x hx =>
        (thetaN_hasSum_nat hn (lt_of_lt_of_le hδ hx)).tsum_eq.symm
      refine (continuousOn_tsum (u := fun k : ℕ =>
          (2 * (k : ℝ) + 1) ^ 2 * (k : ℝ) * Real.exp (-(c * (t / 2)) * (k : ℝ)))
        (fun k => ?_) (summable_poly_mul_exp_neg (mul_pos hc hδ)) (fun k x hx => ?_)).congr heq
      · fun_prop
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-(Real.pi * (k : ℝ) / scaleC n) * x) ≤ Real.exp (-(c * (t / 2)) * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h1 : Real.pi * (k : ℝ) / scaleC n = c * (k : ℝ) := by simp only [c]; ring
          rw [h1]
          have hx' : t / 2 ≤ x := hx
          have hprod : 0 ≤ (c * (k : ℝ)) * (x - t / 2) := mul_nonneg (by positivity) (by linarith)
          nlinarith
        exact mul_le_mul (norm_heckeCoeff_le n k) hexp_le (Real.exp_nonneg _) (by positivity)
    exact (hcont_ici.continuousAt (Ici_mem_nhds (by linarith : t / 2 < t))).continuousWithinAt
  exact hcont.locallyIntegrableOn isOpen_Ioi.measurableSet

/-- The strong functional-equation pair for `Θ_n(t)`. -/
noncomputable def congruentFEPair {n : ℕ} (hn0 : 0 < n) (hn : Squarefree n) : WeakFEPair ℂ where
  f := thetaN n
  g := thetaN n
  k := 2
  ε := rootSign n
  f₀ := 0
  g₀ := 0
  hf_int := thetaN_locallyIntegrableOn hn0
  hg_int := thetaN_locallyIntegrableOn hn0
  hk := by norm_num
  hε := by unfold rootSign; split_ifs <;> norm_num
  h_feq := fun x hx => by
    rw [thetaN_functional_equation hn0 hn hx]
    simp only [smul_eq_mul, show (x : ℝ) ^ (2 : ℝ) = x ^ 2 by exact_mod_cast Real.rpow_two x]
    push_cast; ring
  hf_top := thetaN_isBigO_rpow hn0
  hg_top := thetaN_isBigO_rpow hn0

lemma congruentFEPair_isStrong {n : ℕ} (hn0 : 0 < n) (hn : Squarefree n) :
    IsStrongFEPair (congruentFEPair hn0 hn) := ⟨rfl, rfl⟩

/-- On `Re s > 4`, `Λ(s) = (scaleC n / π)^s * Γ(s) * (congruentCurve n).LSeries s`. -/
lemma Λ_eq_LSeries {n : ℕ} (hn0 : 0 < n) (hn : Squarefree n) {s : ℂ} (hs : 4 < s.re) :
    (congruentFEPair hn0 hn).Λ s =
      ((scaleC n / Real.pi : ℝ) : ℂ) ^ s * Complex.Gamma s * (congruentCurve n).LSeries s := by
  have hstrong := congruentFEPair_isStrong hn0 hn
  rw [hstrong.Λ_eq]
  change mellin (thetaN n) s = _
  have hCpos : 0 < scaleC n := scaleC_pos hn0
  have hcpos : 0 < Real.pi / scaleC n := div_pos Real.pi_pos hCpos
  let p : ℕ → ℝ := fun k => Real.pi * (k : ℝ) / scaleC n
  have h_sum : Summable fun k : ℕ => ‖heckeCoeff n k‖ / (p k) ^ s.re := by
    have hnat : Summable fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ (s.re - 3) := by
      simpa using (Real.summable_one_div_nat_rpow (p := s.re - 3)).mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun k => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))
      (fun k => ?_) (hnat.mul_left (9 * (scaleC n / Real.pi) ^ s.re))
    rcases k with _ | k
    · simp [heckeCoeff_zero, p]; positivity
    · set m : ℕ := k + 1
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hpm : p m = (Real.pi / scaleC n) * (m : ℝ) := by simp only [p]; ring
      rw [hpm, Real.mul_rpow hcpos.le hm_pos.le, div_mul_eq_div_div,
        div_eq_mul_inv (‖heckeCoeff n m‖ / (Real.pi / scaleC n) ^ s.re)]
      have hinv : ((Real.pi / scaleC n) ^ s.re)⁻¹ = (scaleC n / Real.pi) ^ s.re := by
        rw [← Real.inv_rpow hcpos.le, inv_div]
      rw [div_eq_mul_inv, hinv]
      have h9 : ‖heckeCoeff n m‖ ≤ 9 * (m : ℝ) ^ (3 : ℝ) := by
        have h3 : (m : ℝ) ^ (3 : ℝ) = (m : ℝ) ^ 3 := by exact_mod_cast Real.rpow_natCast (m : ℝ) 3
        rw [h3]
        calc ‖heckeCoeff n m‖ ≤ (2 * (m : ℝ) + 1) ^ 2 * (m : ℝ) := norm_heckeCoeff_le n m
          _ ≤ (3 * (m : ℝ)) ^ 2 * (m : ℝ) := by gcongr; linarith
          _ = 9 * (m : ℝ) ^ 3 := by ring
      have hpow : (m : ℝ) ^ (3 : ℝ) * ((m : ℝ) ^ s.re)⁻¹ = (1 : ℝ) / (m : ℝ) ^ (s.re - 3) := by
        rw [one_div, ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos, ← Real.rpow_neg hm_pos.le]
        congr 1; ring
      calc ‖heckeCoeff n m‖ * (scaleC n / Real.pi) ^ s.re * ((m : ℝ) ^ s.re)⁻¹
          ≤ (9 * (m : ℝ) ^ (3 : ℝ)) * (scaleC n / Real.pi) ^ s.re * ((m : ℝ) ^ s.re)⁻¹ := by
            gcongr
        _ = 9 * (scaleC n / Real.pi) ^ s.re * ((m : ℝ) ^ (3 : ℝ) * ((m : ℝ) ^ s.re)⁻¹) := by ring
        _ = 9 * (scaleC n / Real.pi) ^ s.re * (1 / (m : ℝ) ^ (s.re - 3)) := by rw [hpow]
  have hmellin := hasSum_mellin (a := heckeCoeff n) (p := p) (F := thetaN n) (s := s)
    (fun k => by
      rcases k with _ | k
      · exact Or.inl (heckeCoeff_zero n)
      · exact Or.inr (by simp only [p]; positivity))
    (by linarith) (fun t ht => thetaN_hasSum_nat hn0 ht) h_sum
  rw [← hmellin.tsum_eq]
  unfold WeierstrassCurve.LSeries LSeries LSeries.term
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rcases k with _ | k
  · simp [heckeCoeff_zero]
  · set m : ℕ := k + 1
    have hm_ne : m ≠ 0 := Nat.succ_ne_zero k
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    simp only [hm_ne, ↓reduceIte, Function.comp_apply, ← heckeCoeff_eq_LFunction hn hn0 m]
    have hpm : ((p m : ℝ) : ℂ) ^ s = ((Real.pi / scaleC n : ℝ) : ℂ) ^ s * (m : ℂ) ^ s := by
      have : (p m : ℝ) = (Real.pi / scaleC n) * (m : ℝ) := by simp only [p]; ring
      rw [this, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hcpos.le hm_pos.le]; simp
    have hinv : (((Real.pi / scaleC n : ℝ) : ℂ) ^ s)⁻¹ = ((scaleC n / Real.pi : ℝ) : ℂ) ^ s := by
      rw [← Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hcpos.le]; exact Real.pi_ne_zero.symm)]
      congr 1; push_cast; field_simp [Real.pi_ne_zero, hCpos.ne']
    rw [hpm, div_mul_eq_div_div, div_eq_mul_inv (_ / _), ← mul_div_assoc, mul_comm (Gamma s),
      div_eq_mul_inv (heckeCoeff n m * _), hinv]
    ring

/-- **Main Theorem (Congruent Numbers from Weak BSD):**
Every squarefree positive integer `n ≡ 5, 6, 7 (mod 8)` is a congruent number,
given `WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve n)`. -/
theorem congruent_of_mod_eight_of_weakBSD {n : ℕ} (hn0 : 0 < n) (hn : Squarefree n)
    (hmod : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)
    (hbsd : WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve n)) :
    IsCongruentNumber n := by
  obtain ⟨L, ⟨hL_mero, hL_eq⟩, hL_ord⟩ := hbsd
  set P := congruentFEPair hn0 hn
  have hstrong := congruentFEPair_isStrong hn0 hn
  have hCpos : 0 < scaleC n := scaleC_pos hn0
  have hcpos : 0 < Real.pi / scaleC n := div_pos Real.pi_pos hCpos
  -- 1. P.Λ 1 = 0 from the functional equation with rootSign n = -1!
  have hroot : rootSign n = -1 := by
    unfold rootSign
    exact ite_eq_left_iff.mpr (fun h => False.elim (h hmod))
  have hΛ1 : P.Λ 1 = 0 := by
    have hfe := P.functional_equation 1
    have hsymm : P.symm.Λ 1 = P.Λ 1 := by
      rw [hstrong.symm_Λ_eq, hstrong.Λ_eq]; rfl
    have hk : (P.k : ℂ) - 1 = 1 := by simp [P, congruentFEPair]; norm_num
    have hε : P.ε = -1 := by simp [P, congruentFEPair, hroot]
    rw [hsymm, hk, hε, smul_eq_mul] at hfe
    linear_combination hfe / 2
  -- 2. Define the entire continuation L_n(s) = (π / scaleC n)^s * (1 / Γ(s)) * P.Λ(s)
  let Ln : ℂ → ℂ := fun s => ((Real.pi / scaleC n : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹ * P.Λ s
  have hLn_diff : Differentiable ℂ Ln := by
    refine ((Differentiable.const_cpow differentiable_id (Or.inl (Complex.ofReal_ne_zero.mpr hcpos.ne'))).mul
      ?_).mul hstrong.differentiable_Λ
    simpa only [one_div] using Complex.differentiable_one_div_Gamma
  have hLn1 : Ln 1 = 0 := by simp [Ln, hΛ1]
  -- 3. Ln agrees with (congruentCurve n).LSeries on Re s > 4
  have hLn_eq : ∀ s : ℂ, 4 < s.re → Ln s = (congruentCurve n).LSeries s := by
    intro s hs
    simp only [Ln]
    rw [Λ_eq_LSeries hn0 hn hs]
    have hGne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hcpow : ((Real.pi / scaleC n : ℝ) : ℂ) ^ s * ((scaleC n / Real.pi : ℝ) : ℂ) ^ s = 1 := by
      rw [← Complex.mul_cpow_ofReal_nonneg hcpos.le (by positivity), ← Complex.ofReal_mul,
        show (Real.pi / scaleC n) * (scaleC n / Real.pi) = 1 by field_simp [Real.pi_ne_zero, hCpos.ne'],
        Complex.ofReal_one, Complex.one_cpow]
    calc ((Real.pi / scaleC n : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
          (((scaleC n / Real.pi : ℝ) : ℂ) ^ s * Complex.Gamma s * (congruentCurve n).LSeries s)
        = (((Real.pi / scaleC n : ℝ) : ℂ) ^ s * ((scaleC n / Real.pi : ℝ) : ℂ) ^ s) *
          ((Complex.Gamma s)⁻¹ * Complex.Gamma s) * (congruentCurve n).LSeries s := by ring
      _ = (congruentCurve n).LSeries s := by rw [hcpow, inv_mul_cancel₀ hGne, one_mul, one_mul]
  -- 4. Ln 20 ≠ 0 (explicit elementary tail bound: ‖Ln 20 - 1‖ ≤ 9 / 2^15 < 1!)
  have hLn20_ne0 : Ln 20 ≠ 0 := by
    rw [hLn_eq 20 (by norm_num)]
    unfold WeierstrassCurve.LSeries LSeries LSeries.term
    have hterm_eq : ∀ k : ℕ, (if k = 0 then (0 : ℂ) else ((congruentCurve n).LFunction k : ℂ) / (k : ℂ) ^ (20 : ℂ)) =
        heckeCoeff n k / (k : ℂ) ^ (20 : ℂ) := fun k => by
      rcases k with _ | k
      · simp [heckeCoeff_zero]
      · simp [heckeCoeff_eq_LFunction hn hn0 (k + 1)]
    simp_rw [Function.comp_apply, hterm_eq]
    have hbound_k : ∀ k : ℕ, 2 ≤ k → ‖heckeCoeff n k / (k : ℂ) ^ (20 : ℂ)‖ ≤ (9 / 32768 : ℝ) * (1 / (k : ℝ) ^ 2) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
      simp only [Complex.re_ofNat]
      have h9 : ‖heckeCoeff n k‖ ≤ 9 * (k : ℝ) ^ 3 := by
        have := norm_heckeCoeff_le n k; nlinarith
      have hpow20 : (k : ℝ) ^ (20 : ℝ) = (k : ℝ) ^ 3 * (k : ℝ) ^ 15 * (k : ℝ) ^ 2 := by
        rw [show (k : ℝ) ^ (20 : ℝ) = (k : ℝ) ^ (20 : ℕ) by exact_mod_cast Real.rpow_natCast (k : ℝ) 20]; ring
      have h15 : (32768 : ℝ) ≤ (k : ℝ) ^ 15 := by
        calc (32768 : ℝ) = (2 : ℝ) ^ 15 := by norm_num
          _ ≤ (k : ℝ) ^ 15 := by gcongr
      rw [hpow20]
      calc ‖heckeCoeff n k‖ / ((k : ℝ) ^ 3 * (k : ℝ) ^ 15 * (k : ℝ) ^ 2)
          ≤ (9 * (k : ℝ) ^ 3) / ((k : ℝ) ^ 3 * (k : ℝ) ^ 15 * (k : ℝ) ^ 2) := by gcongr
        _ = (9 / (k : ℝ) ^ 15) * (1 / (k : ℝ) ^ 2) := by field_simp [hk_pos.ne']
        _ ≤ (9 / 32768) * (1 / (k : ℝ) ^ 2) := by gcongr
    have hsumm_sq : Summable fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      have h1 : Summable fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      exact h1.comp_injective (fun a b h => by omega)
    have hsumm_tail : Summable fun k : ℕ => ‖heckeCoeff n (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (20 : ℂ)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbound_k (k + 2) (by omega))
        (hsumm_sq.mul_left _)
    have hsumm_all : Summable fun k : ℕ => heckeCoeff n k / (k : ℂ) ^ (20 : ℂ) := by
      rw [← summable_nat_add_iff 2]
      exact hsumm_tail.of_norm
    have hsumm_succ : Summable fun b : ℕ => heckeCoeff n (b + 1) / ((b + 1 : ℕ) : ℂ) ^ (20 : ℂ) :=
      hsumm_all.comp_injective Nat.succ_injective
    rw [hsumm_all.tsum_eq_zero_add, hsumm_succ.tsum_eq_zero_add]
    simp only [heckeCoeff_zero, zero_div, zero_add, Nat.cast_one, one_cpow, div_one, heckeCoeff_one]
    have htail_le : ‖∑' k : ℕ, heckeCoeff n (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (20 : ℂ)‖ < 1 := by
      have htele : ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
        have htele_sum : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) 1 := by
          have hpartial : ∀ N : ℕ,
              ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
              1 - 1 / ((N + 1 : ℕ) : ℝ) := fun N => by
            induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
          rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
            have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
            have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 this))]
          simp_rw [hpartial]
          have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
            simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa using tendsto_const_nhds.sub hlim
        conv_rhs => rw [← htele_sum.tsum_eq]
        refine Summable.tsum_le_tsum (fun k => ?_) hsumm_sq htele_sum.summable
        have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hle : ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
          nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ _]
        calc (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2
            ≤ 1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := one_div_le_one_div_of_le (by positivity) hle
          _ = 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
              field_simp [h1.ne', h2.ne']; push_cast; ring
      calc ‖∑' k : ℕ, heckeCoeff n (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (20 : ℂ)‖
          ≤ ∑' k : ℕ, ‖heckeCoeff n (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (20 : ℂ)‖ := norm_tsum_le_tsum_norm hsumm_tail
        _ ≤ ∑' k : ℕ, (9 / 32768 : ℝ) * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
            Summable.tsum_le_tsum (fun k => hbound_k (k + 2) (by omega)) hsumm_tail (hsumm_sq.mul_left _)
        _ = (9 / 32768 : ℝ) * ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := tsum_mul_left
        _ ≤ (9 / 32768 : ℝ) * 1 := by gcongr
        _ < 1 := by norm_num
    intro h0
    have heq : ∑' k : ℕ, heckeCoeff n (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (20 : ℂ) = -1 :=
      eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at htail_le
    exact lt_irrefl _ htail_le
  -- 5. Identity theorem: L agrees with Ln around 1, so meromorphicOrderAt L 1 = meromorphicOrderAt Ln 1!
  have hLn_anal : AnalyticOnNhd ℂ Ln Set.univ := analyticOnNhd_univ_iff_differentiable.mpr hLn_diff
  have hdiff_mero : MeromorphicOn (fun s => L s - Ln s) Set.univ :=
    (hL_mero.meromorphicOn).sub hLn_anal.meromorphicOn
  have hdiff_20 : meromorphicOrderAt (fun s => L s - Ln s) 20 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {s : ℂ | (4 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {s : ℂ | (4 : ℝ) < s.re} ∈ nhds (20 : ℂ) := hopen.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem] with s hs
    rw [hL_eq s (by linarith), hLn_eq s hs, sub_self]
  have hdiff_1 : meromorphicOrderAt (fun s => L s - Ln s) 1 = ⊤ := by
    by_contra hne
    have hall := (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hdiff_mero isConnected_univ).mp
      ⟨⟨1, Set.mem_univ 1⟩, hne⟩
    exact hall ⟨20, Set.mem_univ 20⟩ hdiff_20
  have hL_eq_Ln_nhds : L =ᶠ[nhdsWithin 1 {1}ᶜ] Ln := by
    have h0 := meromorphicOrderAt_eq_top_iff.mp hdiff_1
    exact h0.mono fun s hs => sub_eq_zero.mp hs
  have hord_eq : meromorphicOrderAt L 1 = meromorphicOrderAt Ln 1 := meromorphicOrderAt_congr hL_eq_Ln_nhds
  -- 6. 0 < meromorphicOrderAt Ln 1 (since Ln 1 = 0 and Ln is analytic at 1)
  have hLn_pos : (0 : WithTop ℤ) < meromorphicOrderAt Ln 1 := by
    have h1 : MeromorphicAt Ln 1 := (hLn_anal 1 (Set.mem_univ 1)).meromorphicAt
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos h1]
    have hc : ContinuousAt Ln 1 := (hLn_diff 1).continuousAt
    rw [ContinuousAt, hLn1] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  -- 7. Conclude 0 < finrank ℤ (congruentCurve n).Point → IsCongruentNumber n!
  have hrank_pos : 0 < Module.finrank ℤ (congruentCurve n).Point := by
    rw [hord_eq] at hL_ord
    rw [hL_ord] at hLn_pos
    have : ((0 : ℕ) : WithTop ℤ) < ((Module.finrank ℤ (congruentCurve n).Point : ℕ) : WithTop ℤ) := by
      simpa using hLn_pos
    exact_mod_cast this
  exact congruent_of_finrank_pos hn0 hrank_pos

end CongruentNumbers
