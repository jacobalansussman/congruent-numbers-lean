import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Quadratic Gauss sums at odd primes

`gaussSum2D_prime` transforms the quadratic character of `a² + b²`
with the positive additive character, giving `p` times the character of `u² + v²`.
-/

namespace CongruentNumbers

open Complex Real

/-- Standard additive character `e(k / M) = exp(2πi k / M)`. -/
noncomputable def eMod (M : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))

lemma eMod_zero (M : ℕ) : eMod M 0 = 1 := by
  simp [eMod]

lemma eMod_add (M : ℕ) (j k : ℤ) : eMod M (j + k) = eMod M j * eMod M k := by
  unfold eMod
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eMod_eq_of_modEq {M : ℕ} (hM : M ≠ 0) {j k : ℤ} (h : (M : ℤ) ∣ j - k) :
    eMod M j = eMod M k := by
  obtain ⟨q, hq⟩ := h
  have hj : j = k + (M : ℤ) * q := by linarith
  rw [hj, eMod_add]
  have h1 : eMod M ((M : ℤ) * q) = 1 := by
    unfold eMod
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have harg : 2 * Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hM']
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I q
  rw [h1, mul_one]

lemma eMod_zmod {M : ℕ} [NeZero M] (a : ZMod M) (k : ℤ) (h : (k : ZMod M) = a) :
    eMod M k = eMod M a.val := by
  apply eMod_eq_of_modEq (NeZero.ne M)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h, ZMod.natCast_zmod_val, sub_self]

/-- Additive character `e(x / M)` on `ZMod M`. -/
noncomputable def eZMod {M : ℕ} (x : ZMod M) : ℂ := eMod M x.val

lemma eZMod_add {M : ℕ} [NeZero M] (x y : ZMod M) :
    eZMod (x + y) = eZMod x * eZMod y := by
  unfold eZMod
  rw [← eMod_add]
  symm
  exact eMod_zmod (x + y) ((x.val : ℤ) + (y.val : ℤ)) (by push_cast; simp)

lemma eZMod_zero {M : ℕ} : eZMod (0 : ZMod M) = 1 := by
  simp [eZMod, eMod_zero]

lemma eZMod_ne_one_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    eZMod x ≠ 1 := by
  unfold eZMod eMod
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h1 : (x.val : ℂ) / (p : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc 2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ))
        = 2 * Real.pi * Complex.I * ((x.val : ℤ) : ℂ) / (p : ℂ) := by push_cast; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := mul_comm _ _
  have h2 : ((x.val : ℤ) : ℂ) = ((k * (p : ℤ) : ℤ) : ℂ) := by
    push_cast; exact (div_eq_iff hp).mp h1
  have h3 : (x.val : ℤ) = k * (p : ℤ) := Int.cast_injective h2
  have hdvd : p ∣ x.val := Int.natCast_dvd_natCast.mp ⟨k, by linarith⟩
  have h0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd x.val_lt
  exact hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])

lemma sum_eZMod_eq {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∑ x : ZMod p, eZMod (a * x) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp [eZMod_zero, ZMod.card]
  · have hshift : eZMod a * ∑ x : ZMod p, eZMod (a * x) = ∑ x : ZMod p, eZMod (a * x) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun x => ?_
      simp only [Equiv.coe_addRight, mul_add, mul_one, eZMod_add, mul_comm]
    have hne : eZMod a - 1 ≠ 0 := sub_ne_zero.mpr (eZMod_ne_one_of_ne_zero ha)
    exact (mul_eq_zero.mp (by linear_combination hshift)).resolve_left hne

/-- Quadratic character on `ZMod p` lifted to `ℂ`. -/
noncomputable def legC (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℂ :=
  (quadraticChar (ZMod p) x : ℂ)

lemma legC_intCast {p : ℕ} [Fact p.Prime] (k : ℤ) :
    legC p (k : ZMod p) = (legendreSym p k : ℂ) := rfl

lemma legC_mul {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    legC p (x * y) = legC p x * legC p y := by
  simp [legC, map_mul]

lemma legC_zero {p : ℕ} [Fact p.Prime] : legC p 0 = 0 := by
  simp [legC]

lemma legC_one {p : ℕ} [Fact p.Prime] : legC p 1 = 1 := by
  simp [legC]

lemma legC_sq {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    legC p x * legC p x = 1 := by
  unfold legC
  have h : quadraticChar (ZMod p) x ^ 2 = 1 := quadraticChar_sq_one hx
  rw [sq] at h
  exact_mod_cast h

lemma sum_legC_eq_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∑ x : ZMod p, legC p x = 0 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hsum : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 :=
    MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one hrc)
  have hcast : ∑ x : ZMod p, legC p x = ((∑ x : ZMod p, quadraticChar (ZMod p) x : ℤ) : ℂ) := by
    push_cast; rfl
  rw [hcast, hsum, Int.cast_zero]

/-- 1D quadratic Gauss sum over `ZMod p`. -/
noncomputable def g1 (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ s : ZMod p, legC p s * eZMod s

lemma sum_legC_eZMod_mul {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ZMod p) :
    ∑ s : ZMod p, legC p s * eZMod (a * s) = legC p a * g1 p := by
  by_cases ha : a = 0
  · subst ha; simp [eZMod_zero, legC_zero, sum_legC_eq_zero hp]
  · have h1 : legC p a * ∑ s : ZMod p, legC p s * eZMod (a * s) = g1 p := by
      rw [Finset.mul_sum]; unfold g1
      refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun s => ?_
      simp only [Equiv.mulLeft₀_apply, ← mul_assoc, ← legC_mul]
    calc ∑ s : ZMod p, legC p s * eZMod (a * s)
        = (legC p a * legC p a) * ∑ s : ZMod p, legC p s * eZMod (a * s) := by
            rw [legC_sq ha, one_mul]
      _ = legC p a * (legC p a * ∑ s : ZMod p, legC p s * eZMod (a * s)) := mul_assoc _ _ _
      _ = legC p a * g1 p := by rw [h1]

lemma g1_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    g1 p * g1 p = legC p (-1) * (p : ℂ) := by
  have h1 : g1 p * g1 p = ∑ x : ZMod p, ∑ y : ZMod p, legC p (x * y) * eZMod (x + y) := by
    unfold g1; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by rw [legC_mul, eZMod_add]; ring
  rw [h1]
  have h2 : ∑ x : ZMod p, ∑ y : ZMod p, legC p (x * y) * eZMod (x + y) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), ∑ t : ZMod p,
        legC p t * eZMod (x * (1 + t)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : ∑ y : ZMod p, legC p ((0 : ZMod p) * y) * eZMod (0 + y) = 0 := by simp [legC_zero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    refine Fintype.sum_equiv (Equiv.mulLeft₀ x hx0).symm _ _ fun y => ?_
    simp only [Equiv.mulLeft₀_symm_apply]
    have hinv : legC p x⁻¹ = legC p x := by
      have h := congrArg (legC p) (mul_inv_cancel₀ hx0)
      rw [legC_mul, legC_one] at h
      calc legC p x⁻¹ = (legC p x * legC p x) * legC p x⁻¹ := by rw [legC_sq hx0, one_mul]
        _ = legC p x * (legC p x * legC p x⁻¹) := mul_assoc _ _ _
        _ = legC p x := by rw [h, mul_one]
    rw [legC_mul, legC_mul, hinv]
    congr 2; field_simp [hx0]
  rw [h2, Finset.sum_comm]
  have h3 : ∑ t : ZMod p, ∑ x ∈ Finset.univ.erase (0 : ZMod p), legC p t * eZMod (x * (1 + t)) =
      ∑ t : ZMod p, legC p t * ((if (1 + t) = 0 then (p : ℂ) else 0) - 1) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]; congr 1
    have hfull := sum_eZMod_eq (1 + t)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hfull
    simp only [mul_zero, eZMod_zero] at hfull
    have hcomm : ∑ x ∈ Finset.univ.erase (0 : ZMod p), eZMod (x * (1 + t)) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), eZMod ((1 + t) * x) :=
      Finset.sum_congr rfl fun x _ => by rw [mul_comm]
    rw [hcomm]; linear_combination hfull
  rw [h3]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_legC_eq_zero hp, sub_zero]
  rw [Finset.sum_eq_single (-1 : ZMod p)]
  · simp
  · intro t _ ht
    have hne : (1 : ZMod p) + t ≠ 0 := fun h => ht (by linear_combination h)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma sum_eZMod_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ a : ZMod p, eZMod (t * a ^ 2) = legC p t * g1 p := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  have hfib : ∀ x : ZMod p,
      ((Finset.univ.filter fun a : ZMod p => a ^ 2 = x).card : ℂ) = 1 + legC p x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hf : Finset.univ.filter (fun a : ZMod p => a ^ 2 = 0) = {0} := by ext a; simp
      rw [hf, Finset.card_singleton, Nat.cast_one, legC_zero, add_zero]
    · by_cases hsq : IsSquare x
      · obtain ⟨r, hr⟩ := hsq
        have hr0 : r ≠ 0 := fun h => hx (by rw [hr, h, mul_zero])
        have hne : r ≠ -r := by
          intro h; apply h2ne
          exact (mul_eq_zero.mp (show (2 : ZMod p) * r = 0 by linear_combination h)).resolve_right hr0
        have hf : Finset.univ.filter (fun a : ZMod p => a ^ 2 = x) = {r, -r} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hr, sq]
          constructor
          · intro h
            rcases mul_eq_zero.mp (show (a - r) * (a + r) = 0 by linear_combination h) with h1 | h2
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
          · rintro (rfl | rfl) <;> ring
        have hleg : legC p x = 1 := by
          have hsq' : IsSquare x := ⟨r, hr⟩
          unfold legC; simp [quadraticChar_apply, quadraticCharFun, hx, hsq']
        rw [hf, Finset.card_pair hne, hleg]; norm_num
      · have hf : Finset.univ.filter (fun a : ZMod p => a ^ 2 = x) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact hsq ⟨a, by rw [← h, sq]⟩
        have hleg : legC p x = -1 := by
          unfold legC; simp [quadraticChar_apply, quadraticCharFun, hx, hsq]
        rw [hf, Finset.card_empty, Nat.cast_zero, hleg]; ring
  calc ∑ a : ZMod p, eZMod (t * a ^ 2)
      = ∑ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ^ 2 = x), eZMod (t * x) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ZMod p => a ^ 2)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ x : ZMod p, (1 + legC p x) * eZMod (t * x) := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, nsmul_eq_mul, hfib x]
    _ = (∑ x : ZMod p, eZMod (t * x)) + ∑ x : ZMod p, legC p x * eZMod (t * x) := by
          simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
    _ = legC p t * g1 p := by
          rw [sum_eZMod_eq t, ite_eq_right_iff.mpr (fun h => False.elim (ht h)), zero_add,
            sum_legC_eZMod_mul hp t]

lemma sum_eZMod_quad_shift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0)
    (u : ZMod p) :
    ∑ a : ZMod p, eZMod (t * a ^ 2 + u * a) =
      eZMod (-(4 * t)⁻¹ * u ^ 2) * legC p t * g1 p := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  have hshift : ∑ a : ZMod p, eZMod (t * a ^ 2 + u * a) =
      ∑ a : ZMod p, eZMod (-(4 * t)⁻¹ * u ^ 2 + t * a ^ 2) := by
    refine Fintype.sum_equiv (Equiv.addRight ((2 * t)⁻¹ * u)) _ _ fun a => ?_
    simp only [Equiv.coe_addRight]
    congr 1
    have h4 : (4 : ZMod p) = 2 * 2 := by ring
    have h4ne : (4 : ZMod p) ≠ 0 := by rw [h4]; exact mul_ne_zero h2ne h2ne
    field_simp [h4ne, h2ne, ht]; ring
  rw [hshift]
  simp_rw [eZMod_add, ← Finset.mul_sum, sum_eZMod_sq hp ht, mul_assoc]

/-- **Main 2D Quadratic Gauss Sum Identity (prime `p`):**
For every odd prime `p` and all `u, v : ZMod p`,
`∑ a b : ZMod p, (a² + b² / p) · e((au + bv) / p) = p · (u² + v² / p)`. -/
theorem gaussSum2D_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (u v : ZMod p) :
    ∑ a : ZMod p, ∑ b : ZMod p, legC p (a ^ 2 + b ^ 2) * eZMod (a * u + b * v) =
      (p : ℂ) * legC p (u ^ 2 + v ^ 2) := by
  have hneg1_ne : (-1 : ZMod p) ≠ 0 := fun h => one_ne_zero (neg_eq_zero.mp h)
  have hneg1 : legC p (-1) * legC p (-1) = 1 := legC_sq hneg1_ne
  have hg1_ne : g1 p ≠ 0 := by
    intro h0
    have hsq := g1_sq hp; rw [h0, mul_zero] at hsq
    have hleg : legC p (-1) ≠ 0 := fun hl => zero_ne_one (by rw [hl, mul_zero] at hneg1; exact hneg1)
    exact mul_ne_zero hleg (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hsq.symm
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  have hleg_expand : ∀ x : ZMod p,
      g1 p * legC p x = ∑ t : ZMod p, legC p t * eZMod (t * x) := by
    intro x
    have h := sum_legC_eZMod_mul hp x; rw [mul_comm] at h
    exact h.symm.trans (Finset.sum_congr rfl fun t _ => by rw [mul_comm t x])
  apply mul_left_cancel₀ hg1_ne
  rw [Finset.mul_sum]
  have hstep1 :
      ∑ a : ZMod p, g1 p * ∑ b : ZMod p, legC p (a ^ 2 + b ^ 2) * eZMod (a * u + b * v) =
      ∑ t : ZMod p, legC p t *
        (∑ a : ZMod p, eZMod (t * a ^ 2 + u * a)) *
        (∑ b : ZMod p, eZMod (t * b ^ 2 + v * b)) := by
    have hlhs : ∀ a : ZMod p,
        g1 p * ∑ b : ZMod p, legC p (a ^ 2 + b ^ 2) * eZMod (a * u + b * v) =
        ∑ t : ZMod p, ∑ b : ZMod p,
          legC p t * eZMod (t * a ^ 2 + u * a) * eZMod (t * b ^ 2 + v * b) := by
      intro a; rw [Finset.mul_sum]
      calc ∑ b : ZMod p, g1 p * (legC p (a ^ 2 + b ^ 2) * eZMod (a * u + b * v))
          = ∑ b : ZMod p, ∑ t : ZMod p,
              legC p t * eZMod (t * (a ^ 2 + b ^ 2)) * eZMod (a * u + b * v) :=
            Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, hleg_expand, Finset.sum_mul]
        _ = ∑ t : ZMod p, ∑ b : ZMod p,
              legC p t * eZMod (t * a ^ 2 + u * a) * eZMod (t * b ^ 2 + v * b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
            rw [mul_assoc, mul_assoc, ← eZMod_add, ← eZMod_add]; congr 2; ring
    simp_rw [hlhs]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    calc ∑ a : ZMod p, ∑ b : ZMod p,
          legC p t * eZMod (t * a ^ 2 + u * a) * eZMod (t * b ^ 2 + v * b)
        = ∑ a : ZMod p, (legC p t * eZMod (t * a ^ 2 + u * a)) *
            ∑ b : ZMod p, eZMod (t * b ^ 2 + v * b) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ = (∑ a : ZMod p, legC p t * eZMod (t * a ^ 2 + u * a)) *
            ∑ b : ZMod p, eZMod (t * b ^ 2 + v * b) := (Finset.sum_mul ..).symm
      _ = _ := by rw [← Finset.mul_sum]
  rw [hstep1]
  have hstep2 :
      ∑ t : ZMod p, legC p t *
        (∑ a : ZMod p, eZMod (t * a ^ 2 + u * a)) *
        (∑ b : ZMod p, eZMod (t * b ^ 2 + v * b)) =
      g1 p * g1 p * ∑ t : ZMod p, legC p t * eZMod (-(4 * t)⁻¹ * (u ^ 2 + v ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = 0
    · subst ht; simp [legC_zero]
    · rw [sum_eZMod_quad_shift hp ht u, sum_eZMod_quad_shift hp ht v]
      have harg : -(4 * t)⁻¹ * u ^ 2 + -(4 * t)⁻¹ * v ^ 2 = -(4 * t)⁻¹ * (u ^ 2 + v ^ 2) := by ring
      calc legC p t * (eZMod (-(4 * t)⁻¹ * u ^ 2) * legC p t * g1 p) *
              (eZMod (-(4 * t)⁻¹ * v ^ 2) * legC p t * g1 p)
          = g1 p * g1 p * ((legC p t * legC p t) * legC p t) *
              (eZMod (-(4 * t)⁻¹ * u ^ 2) * eZMod (-(4 * t)⁻¹ * v ^ 2)) := by ring
        _ = g1 p * g1 p * (legC p t * eZMod (-(4 * t)⁻¹ * (u ^ 2 + v ^ 2))) := by
              rw [legC_sq ht, one_mul, ← eZMod_add, harg]; ring
  rw [hstep2]
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2ne h2ne
  have hsub : ∑ t : ZMod p, legC p t * eZMod (-(4 * t)⁻¹ * (u ^ 2 + v ^ 2)) =
      legC p (-1) * (g1 p * legC p (u ^ 2 + v ^ 2)) := by
    rw [hleg_expand, Finset.mul_sum]
    refine Fintype.sum_equiv
      { toFun := fun t : ZMod p => -(4 * t)⁻¹
        invFun := fun s : ZMod p => -(4 * s)⁻¹
        left_inv := fun t => by
          by_cases ht : t = 0
          · subst ht; simp
          · field_simp [h4ne, ht]
        right_inv := fun s => by
          by_cases hs : s = 0
          · subst hs; simp
          · field_simp [h4ne, hs] } _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk]
    by_cases ht : t = 0
    · subst ht; simp [legC_zero]
    · have h4sq : legC p 4 = 1 := by
        have h42 : (4 : ZMod p) = 2 * 2 := by ring
        rw [h42, legC_mul, legC_sq h2ne]
      have hmul : (-1 : ZMod p) * (-(4 * t)⁻¹) * (4 * t) = 1 := by field_simp [h4ne, ht]
      have hinv : legC p (-(4 * t)⁻¹) = legC p (-1) * legC p t := by
        have h := congrArg (legC p) hmul
        rw [legC_mul, legC_mul, legC_mul, h4sq, one_mul, legC_one] at h
        calc legC p (-(4 * t)⁻¹)
            = (legC p (-1) * legC p (-1)) * (legC p t * legC p t) * legC p (-(4 * t)⁻¹) := by
                rw [hneg1, legC_sq ht]; ring
          _ = (legC p (-1) * legC p t) * (legC p (-1) * legC p (-(4 * t)⁻¹) * legC p t) := by ring
          _ = legC p (-1) * legC p t := by rw [h, mul_one]
      rw [hinv]
      linear_combination -eZMod (-(4 * t)⁻¹ * (u ^ 2 + v ^ 2)) * legC p t * hneg1
  rw [hsub, g1_sq hp]
  calc legC p (-1) * (p : ℂ) * (legC p (-1) * (g1 p * legC p (u ^ 2 + v ^ 2)))
      = (legC p (-1) * legC p (-1)) * (g1 p * ((p : ℂ) * legC p (u ^ 2 + v ^ 2))) := by ring
    _ = g1 p * ((p : ℂ) * legC p (u ^ 2 + v ^ 2)) := by rw [hneg1, one_mul]

end CongruentNumbers
