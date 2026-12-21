import CongruentNumbers.GaussSum2D
import CongruentNumbers.DFT2D
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Counting points at good primes

For an odd prime `p` not dividing `n`, `card_congruentCurveMod_eq`
counts the point at infinity and the fibers of the affine coordinate.

`sum_legC_congruentCurve_twist` extracts the quadratic twist factor.
For `p % 4 = 3`, negating the variable gives cancellation.
`ap_congruentCurveMod_three_mod_four` concludes that the trace vanishes.

## Split primes
`QuarticJacobi` proves `ap_congruentCurveMod_one_mod_four` using a quartic character.
-/

namespace CongruentNumbers

open Complex Real

/-- The congruent-number curve `E_n` reduced modulo `p`. -/
def congruentCurveMod (n p : ℕ) : WeierstrassCurve.Affine (ZMod p) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -((n : ZMod p) ^ 2), a₆ := 0 }

lemma congruentCurveMod_isElliptic {n p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hpn : ¬ (p ∣ n)) :
    (congruentCurveMod n p).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : (congruentCurveMod n p).Δ = 64 * (n : ZMod p) ^ 6 := by
    simp [congruentCurveMod, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  rw [hΔ, isUnit_iff_ne_zero]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  have h64 : (64 : ZMod p) ≠ 0 := by
    have : (64 : ZMod p) = (2 : ZMod p) ^ 6 := by norm_num
    rw [this]; exact pow_ne_zero 6 h2
  have hn : (n : ZMod p) ≠ 0 := by
    intro h; exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
  exact mul_ne_zero h64 (pow_ne_zero 6 hn)

/-- Fiber count of `y ↦ y²` in `ZMod p` for odd prime `p`. -/
lemma card_sq_eq_legC {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (v : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = v).card : ℂ) = 1 + legC p v := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  by_cases hv : v = 0
  · subst hv
    have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by ext y; simp
    rw [hf, Finset.card_singleton, Nat.cast_one, legC_zero, add_zero]
  · by_cases hsq : IsSquare v
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h => hv (by rw [hr, h, mul_zero])
      have hne : r ≠ -r := fun h => h2ne ((mul_eq_zero.mp (show (2 : ZMod p) * r = 0 by linear_combination h)).resolve_right hr0)
      have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = v) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hr, sq]
        constructor
        · intro h
          rcases mul_eq_zero.mp (show (y - r) * (y + r) = 0 by linear_combination h) with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
        · rintro (rfl | rfl) <;> ring
      have hleg : legC p v = 1 := by
        have hsq' : IsSquare v := ⟨r, hr⟩
        unfold legC; simp [quadraticChar_apply, quadraticCharFun, hv, hsq']
      rw [hf, Finset.card_pair hne, hleg]; norm_num
    · have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = v) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact hsq ⟨y, by rw [← h, sq]⟩
      have hleg : legC p v = -1 := by
        unfold legC; simp [quadraticChar_apply, quadraticCharFun, hv, hsq]
      rw [hf, Finset.card_empty, Nat.cast_zero, hleg]; ring

/-- Point count of `E_n(𝔽_p)` via Legendre sums. -/
lemma card_congruentCurveMod_eq {n p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hpn : ¬ (p ∣ n)) :
    ((Nat.card (congruentCurveMod n p).Point : ℤ) : ℂ) =
      (p : ℂ) + 1 + ∑ x : ZMod p, legC p (x ^ 3 - (n : ZMod p) ^ 2 * x) := by
  classical
  have hell : (congruentCurveMod n p).IsElliptic := congruentCurveMod_isElliptic hp hpn
  let S := Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 - (n : ZMod p) ^ 2 * q.1
  have hns : ∀ q : ZMod p × ZMod p, q ∈ S ↔ (congruentCurveMod n p).Nonsingular q.1 q.2 := by
    intro q
    have heq : (congruentCurveMod n p).Equation q.1 q.2 ↔ q.2 ^ 2 = q.1 ^ 3 - (n : ZMod p) ^ 2 * q.1 := by
      simp [congruentCurveMod, WeierstrassCurve.Affine.equation_iff]; ring_nf
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      refine ⟨heq.mpr h, ?_⟩
      simp only [congruentCurveMod, zero_mul, add_zero, mul_zero]
      have h2ne : (2 : ZMod p) ≠ 0 := fun h2 => by
        have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2))
        have := (Fact.out : p.Prime).two_le; omega
      have hn0 : (n : ZMod p) ≠ 0 := fun hn => hpn ((ZMod.natCast_eq_zero_iff n p).mp hn)
      by_cases hy : q.2 = 0
      · left
        rw [hy] at h
        have hfac : q.1 * (q.1 - (n : ZMod p)) * (q.1 + (n : ZMod p)) = 0 := by linear_combination -h
        intro hdx
        have hdx' : 3 * q.1 ^ 2 - (n : ZMod p) ^ 2 = 0 := by linear_combination -hdx
        rcases mul_eq_zero.mp hfac with h1 | h2
        · rcases mul_eq_zero.mp h1 with hq0 | hqn
          · rw [hq0] at hdx'; exact hn0 (sq_eq_zero_iff.mp (by linear_combination -hdx'))
          · have hqn' : q.1 = (n : ZMod p) := sub_eq_zero.mp hqn
            rw [hqn'] at hdx'
            have : (2 : ZMod p) * (n : ZMod p) ^ 2 = 0 := by linear_combination hdx'
            exact (mul_eq_zero.mp this).elim h2ne (pow_ne_zero 2 hn0)
        · have hqn' : q.1 = -(n : ZMod p) := add_eq_zero_iff_eq_neg.mp h2
          rw [hqn'] at hdx'
          have : (2 : ZMod p) * (n : ZMod p) ^ 2 = 0 := by linear_combination hdx'
          exact (mul_eq_zero.mp this).elim h2ne (pow_ne_zero 2 hn0)
      · right
        intro hdy
        have : (2 : ZMod p) * q.2 = 0 := by linear_combination hdy
        exact (mul_eq_zero.mp this).elim h2ne hy
    · intro h; exact heq.mp h.left
  -- Equiv between Point and Option S
  let e : (congruentCurveMod n p).Point ≃ Option {q : ZMod p × ZMod p // q ∈ S} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), (hns (x, y)).mpr h⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨q, hq⟩ => .some q.1 q.2 ((hns q).mp hq)
      left_inv := fun P => by cases P <;> rfl
      right_inv := fun o => by rcases o with _ | ⟨⟨x, y⟩, hq⟩ <;> rfl }
  have hcard : Nat.card (congruentCurveMod n p).Point = 1 + S.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    ring
  have hScard : (S.card : ℂ) = (p : ℂ) + ∑ x : ZMod p, legC p (x ^ 3 - (n : ZMod p) ^ 2 * x) := by
    have hfib : S.card = ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - (n : ZMod p) ^ 2 * x).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := (Finset.univ : Finset (ZMod p)))
        (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.card_bij (fun q _ => q.2) (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ h => ?_) (fun y hy => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hq ⊢
        rw [← hq.2]; exact hq.1
      · simp only [Finset.mem_filter] at hq₁ hq₂
        exact Prod.ext (hq₁.2.trans hq₂.2.symm) h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨(x, y), by simp [S, hy], rfl⟩
    rw [hfib, Nat.cast_sum]
    simp_rw [card_sq_eq_legC hp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
    simp
  rw [hcard]; push_cast; rw [hScard]; ring

/-- Quadratic twist identity: `∑ x, (x³ - n² x / p) = (n / p) * ∑ t, (t³ - t / p)`. -/
lemma sum_legC_congruentCurve_twist {n p : ℕ} [Fact p.Prime] (hpn : ¬ (p ∣ n)) :
    ∑ x : ZMod p, legC p (x ^ 3 - (n : ZMod p) ^ 2 * x) =
      legC p (n : ZMod p) * ∑ t : ZMod p, legC p (t ^ 3 - t) := by
  have hn0 : (n : ZMod p) ≠ 0 := fun h => hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ (n : ZMod p) hn0) _ _ fun t => ?_).symm
  simp only [Equiv.mulLeft₀_apply]
  have hfac : ((n : ZMod p) * t) ^ 3 - (n : ZMod p) ^ 2 * ((n : ZMod p) * t) =
      ((n : ZMod p) * (n : ZMod p)) * (n : ZMod p) * (t ^ 3 - t) := by ring
  rw [hfac, legC_mul, legC_mul, legC_mul, legC_sq hn0, one_mul]

/-- For `p ≡ 3 (mod 4)`, `∑ t : ZMod p, (t³ - t / p) = 0`, hence `a_p(E_n) = 0`. -/
lemma sum_legC_E1_three_mod_four {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    ∑ t : ZMod p, legC p (t ^ 3 - t) = 0 := by
  have hneg1 : legC p (-1) = -1 := by
    rw [show (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) by norm_num, legC_intCast,
      legendreSym.at_neg_one (by omega)]
    have hχ4 : ZMod.χ₄ (p : ZMod 4) = -1 := by
      have hcast : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
        conv_lhs => rw [← Nat.mod_add_div p 4]
        push_cast; simp [show (4 : ZMod 4) = 0 by decide]
      rw [hcast, hp3]; decide
    rw [hχ4]; norm_num
  have hsym : ∑ t : ZMod p, legC p (t ^ 3 - t) = - ∑ t : ZMod p, legC p (t ^ 3 - t) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun t => ?_
    simp only [Equiv.neg_apply]
    have h1 : (-t) ^ 3 - -t = (-1 : ZMod p) * (t ^ 3 - t) := by ring
    rw [h1, legC_mul, hneg1]; ring
  linear_combination hsym / 2

/-- For `p ≡ 3 (mod 4)` with `p ∤ n`, `p + 1 - #E_n(𝔽_p) = 0`. -/
theorem ap_congruentCurveMod_three_mod_four {n p : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hpn : ¬ (p ∣ n)) :
    ((p : ℤ) + 1 - (Nat.card (congruentCurveMod n p).Point : ℤ) : ℂ) = 0 := by
  have hcard := card_congruentCurveMod_eq (n := n) (p := p) (by omega) hpn
  rw [sum_legC_congruentCurve_twist hpn, sum_legC_E1_three_mod_four hp3, mul_zero, add_zero] at hcard
  push_cast at hcard ⊢
  linear_combination -hcard

end CongruentNumbers
