import CongruentNumbers.QuarticJacobi
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Gaussian integer weights

`gNorm` is the natural number norm of a Gaussian integer.
`psiN` multiplies the finite weight `chiN` by the complex image of the element.

## Results in this file

* `unitPrimary_mul` treats the primary normalization.
* `psiN_mul` proves complete multiplicativity of the Gaussian weight.
* `psiN_unit_eq_one` evaluates the weight on all four units.
* `psiN_mul_unit` proves unit invariance.

## Downstream coefficients
`HeckeDirichlet` defines `heckeCoeff`. `HeckePrimePowers` evaluates it at prime powers.
-/

namespace CongruentNumbers

open Complex Real

/-- Completely multiplicative Hecke grossencharacter `ψ_n(z) = χ_n(z) · z` on `ℤ[i]`. -/
noncomputable def psiN (n : ℕ) (z : GaussianInt) : ℂ :=
  chiN n z.re z.im * gToC z

/-- The norm `a² + b²` of a Gaussian integer as a natural number. -/
def gNorm (z : GaussianInt) : ℕ :=
  (z.re ^ 2 + z.im ^ 2).toNat

lemma gNorm_intCast (z : GaussianInt) : (gNorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  unfold gNorm
  exact Int.toNat_of_nonneg (by positivity)

lemma gNorm_mul (z w : GaussianInt) : gNorm (z * w) = gNorm z * gNorm w := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [gNorm_intCast, gNorm_intCast, gNorm_intCast]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

lemma gNorm_star (z : GaussianInt) : gNorm (star z) = gNorm z := by
  apply Nat.cast_injective (R := ℤ)
  rw [gNorm_intCast, gNorm_intCast]
  rcases z with ⟨zr, zi⟩; simp

lemma unitPrimary_mul_gToC (z : GaussianInt) :
    ∃ u : GaussianInt, (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) ∧
      ((z.re + z.im) % 2 = 1 →
        unitPrimary z.re z.im = gToC u ∧
        (u * z).re % 2 = 1 ∧ (u * z).im % 2 = 0 ∧ ((u * z).re + (u * z).im) % 4 = 1) := by
  unfold unitPrimary
  by_cases h1 : z.re % 2 = 1 ∧ z.im % 2 = 0
  · by_cases h1a : (z.re + z.im) % 4 = 1
    · refine ⟨⟨1, 0⟩, Or.inl rfl, fun _ => ?_⟩
      simp [h1, h1a, gToC]
    · refine ⟨⟨-1, 0⟩, Or.inr (Or.inl rfl), fun _ => ?_⟩
      simp [h1, h1a, gToC]; omega
  · by_cases h2 : z.re % 2 = 0 ∧ z.im % 2 = 1
    · by_cases h2a : (z.re - z.im) % 4 = 1
      · refine ⟨⟨0, 1⟩, Or.inr (Or.inr (Or.inl rfl)), fun _ => ?_⟩
        simp [h2, h2a, gToC]; omega
      · refine ⟨⟨0, -1⟩, Or.inr (Or.inr (Or.inr rfl)), fun _ => ?_⟩
        simp [h2, h2a, gToC]; omega
    · refine ⟨⟨1, 0⟩, Or.inl rfl, fun hodd => False.elim ?_⟩
      omega

lemma unitPrimary_eq_of_primary {z : GaussianInt}
    (hre : z.re % 2 = 1) (him : z.im % 2 = 0) (hsum : (z.re + z.im) % 4 = 1) :
    unitPrimary z.re z.im = 1 := by
  unfold unitPrimary
  simp [hre, him, hsum]

lemma unitPrimary_eq_zero_of_even {z : GaussianInt} (hev : (z.re + z.im) % 2 = 0) :
    unitPrimary z.re z.im = 0 := by
  unfold unitPrimary
  have h1 : ¬ (z.re % 2 = 1 ∧ z.im % 2 = 0) := by omega
  have h2 : ¬ (z.re % 2 = 0 ∧ z.im % 2 = 1) := by omega
  rw [ite_eq_right_iff.mpr (fun h => False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h => False.elim (h2 h))]

/-- `unitPrimary z * z` is completely multiplicative on `ℤ[i]`! -/
lemma unitPrimary_mul (z w : GaussianInt) :
    unitPrimary (z * w).re (z * w).im * gToC (z * w) =
      (unitPrimary z.re z.im * gToC z) * (unitPrimary w.re w.im * gToC w) := by
  have hpar_zw : ((z * w).re + (z * w).im) % 2 = ((z.re + z.im) * (w.re + w.im)) % 2 := by
    have : (z * w).re + (z * w).im = (z.re + z.im) * (w.re + w.im) - 2 * (z.im * w.im) := by
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
    rw [this]; omega
  by_cases hz : (z.re + z.im) % 2 = 0
  · have hzw : ((z * w).re + (z * w).im) % 2 = 0 := by
      rw [hpar_zw, Int.mul_emod, hz, zero_mul, Int.zero_emod]
    rw [unitPrimary_eq_zero_of_even hz, unitPrimary_eq_zero_of_even hzw]; ring
  by_cases hw : (w.re + w.im) % 2 = 0
  · have hzw : ((z * w).re + (z * w).im) % 2 = 0 := by
      rw [hpar_zw, Int.mul_emod, hw, mul_zero, Int.zero_emod]
    rw [unitPrimary_eq_zero_of_even hw, unitPrimary_eq_zero_of_even hzw]; ring
  have hz1 : (z.re + z.im) % 2 = 1 := by omega
  have hw1 : (w.re + w.im) % 2 = 1 := by omega
  obtain ⟨uz, huz, hzspec⟩ := unitPrimary_mul_gToC z
  obtain ⟨uw, huw, hwspec⟩ := unitPrimary_mul_gToC w
  obtain ⟨hz_eq, hz_re, hz_im, hz_sum⟩ := hzspec hz1
  obtain ⟨hw_eq, hw_re, hw_im, hw_sum⟩ := hwspec hw1
  -- Product (uz * z) * (uw * w) is primary!
  set p1 := uz * z
  set p2 := uw * w
  have hp_re : (p1 * p2).re % 2 = 1 := by
    have hre : (p1 * p2).re = p1.re * p2.re - p1.im * p2.im := by
      simp only [Zsqrtd.re_mul]; ring
    rw [hre]
    have h1 : (p1.re * p2.re) % 2 = 1 := by rw [Int.mul_emod, hz_re, hw_re]; norm_num
    have h2 : (p1.im * p2.im) % 2 = 0 := by rw [Int.mul_emod, hz_im, hw_im]; norm_num
    omega
  have hp_im : (p1 * p2).im % 2 = 0 := by
    simp only [Zsqrtd.im_mul]
    have h1 : (p1.re * p2.im) % 2 = 0 := by rw [Int.mul_emod, hz_re, hw_im]; norm_num
    have h2 : (p1.im * p2.re) % 2 = 0 := by rw [Int.mul_emod, hz_im, hw_re]; norm_num
    omega
  have hp_sum : ((p1 * p2).re + (p1 * p2).im) % 4 = 1 := by
    have h4 : (p1.im * p2.im) % 4 = 0 := by
      obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hz_im
      obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hw_im
      rw [ha, hb, show 2 * a * (2 * b) = 4 * (a * b) by ring]; omega
    have hprod : (p1 * p2).re + (p1 * p2).im =
        (p1.re + p1.im) * (p2.re + p2.im) - 2 * (p1.im * p2.im) := by
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
    rw [hprod]
    have hmul : ((p1.re + p1.im) * (p2.re + p2.im)) % 4 = 1 := by
      rw [Int.mul_emod, hz_sum, hw_sum]; norm_num
    omega
  -- Now uz * uw is a unit, and (uz * uw) * (z * w) = p1 * p2 is primary!
  -- Show unitPrimary (z * w) = gToC (uz * uw)
  have hzw1 : ((z * w).re + (z * w).im) % 2 = 1 := by
    rw [hpar_zw, Int.mul_emod, hz1, hw1]; norm_num
  obtain ⟨uzw, huzw, hzwspec⟩ := unitPrimary_mul_gToC (z * w)
  obtain ⟨hzw_eq, hzw_re, hzw_im, hzw_sum⟩ := hzwspec hzw1
  -- Both uzw * (z * w) and (uz * uw) * (z * w) are primary and differ by a unit!
  -- Only unit fixing primary is 1!
  have hunit_eq : uzw = uz * uw := by
    have hzw_ne : z * w ≠ 0 := by
      intro h0; rw [h0] at hzw1; simp at hzw1
    -- u_diff = uzw * star (uz * uw) is a unit in {1, -1, i, -i}
    have hunits_closed : ∀ u : GaussianInt,
        (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) →
        ∀ v : GaussianInt,
        (v = ⟨1, 0⟩ ∨ v = ⟨-1, 0⟩ ∨ v = ⟨0, 1⟩ ∨ v = ⟨0, -1⟩) →
        u * v = ⟨1, 0⟩ ∨ u * v = ⟨-1, 0⟩ ∨ u * v = ⟨0, 1⟩ ∨ u * v = ⟨0, -1⟩ := by
      rintro u (rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl) <;> decide
    have hstar_unit : ∀ u : GaussianInt,
        (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) →
        star u = ⟨1, 0⟩ ∨ star u = ⟨-1, 0⟩ ∨ star u = ⟨0, 1⟩ ∨ star u = ⟨0, -1⟩ := by
      rintro u (rfl | rfl | rfl | rfl) <;> decide
    have hmul_star_unit : ∀ u : GaussianInt,
        (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) → u * star u = 1 := by
      rintro u (rfl | rfl | rfl | rfl) <;> decide
    have hu12 := hunits_closed uz huz uw huw
    set d := uzw * star (uz * uw)
    have hd : d = ⟨1, 0⟩ ∨ d = ⟨-1, 0⟩ ∨ d = ⟨0, 1⟩ ∨ d = ⟨0, -1⟩ :=
      hunits_closed uzw huzw (star (uz * uw)) (hstar_unit _ hu12)
    have hrel : d * (p1 * p2) = uzw * (z * w) := by
      have h1 : p1 * p2 = (uz * uw) * (z * w) := by simp only [p1, p2]; ring
      rw [h1]
      calc d * ((uz * uw) * (z * w))
          = uzw * ((uz * uw) * star (uz * uw)) * (z * w) := by simp only [d]; ring
        _ = uzw * (z * w) := by rw [hmul_star_unit _ hu12, mul_one]
    have hd1 : d = ⟨1, 0⟩ := by
      rcases hd with h | h | h | h
      · exact h
      · exfalso
        have hre' : (d * (p1 * p2)).re = -(p1 * p2).re := by rw [h]; simp [Zsqrtd.re_mul]
        have him' : (d * (p1 * p2)).im = -(p1 * p2).im := by rw [h]; simp [Zsqrtd.im_mul]
        rw [hrel] at hre' him'; omega
      · exfalso
        have hre' : (d * (p1 * p2)).re = -(p1 * p2).im := by rw [h]; simp [Zsqrtd.re_mul]
        rw [hrel] at hre'; omega
      · exfalso
        have hre' : (d * (p1 * p2)).re = (p1 * p2).im := by rw [h]; simp [Zsqrtd.re_mul]
        rw [hrel] at hre'; omega
    calc uzw = uzw * ((uz * uw) * star (uz * uw)) := by rw [hmul_star_unit _ hu12, mul_one]
      _ = d * (uz * uw) := by simp only [d]; ring
      _ = uz * uw := by rw [hd1]; exact one_mul _
  rw [hzw_eq, hz_eq, hw_eq, hunit_eq, gToC_mul, gToC_mul]; ring

/-- Complete multiplicativity of `psiN n` on `ℤ[i]`. -/
theorem psiN_mul (n : ℕ) (z w : GaussianInt) :
    psiN n (z * w) = psiN n z * psiN n w := by
  unfold psiN chiN
  have hnorm : (z * w).re ^ 2 + (z * w).im ^ 2 = (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  split_ifs with hodd
  · unfold chi2Odd
    rw [hnorm, jacobiSym.mul_left, Int.cast_mul]
    calc unitPrimary (z * w).re (z * w).im * ((jacobiSym (z.re ^ 2 + z.im ^ 2) n : ℂ) *
            (jacobiSym (w.re ^ 2 + w.im ^ 2) n : ℂ)) * gToC (z * w)
        = (unitPrimary (z * w).re (z * w).im * gToC (z * w)) *
            ((jacobiSym (z.re ^ 2 + z.im ^ 2) n : ℂ) * (jacobiSym (w.re ^ 2 + w.im ^ 2) n : ℂ)) := by ring
      _ = _ := by rw [unitPrimary_mul]; ring
  · unfold chi2Even
    rw [hnorm, jacobiSym.mul_left, Int.cast_mul]
    -- Check (2 / N(z*w)) = (2 / N(z)) * (2 / N(w)) when both N(z), N(w) are odd!
    by_cases hz : (z.re + z.im) % 2 = 0
    · have hzw : ((z * w).re + (z * w).im) % 2 = 0 := by
        have : (z * w).re + (z * w).im = (z.re + z.im) * (w.re + w.im) - 2 * (z.im * w.im) := by
          simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
        rw [this, Int.sub_emod, Int.mul_emod (z.re + z.im), hz]; omega
      rw [unitPrimary_eq_zero_of_even hz, unitPrimary_eq_zero_of_even hzw]; ring
    by_cases hw : (w.re + w.im) % 2 = 0
    · have hzw : ((z * w).re + (z * w).im) % 2 = 0 := by
        have : (z * w).re + (z * w).im = (z.re + z.im) * (w.re + w.im) - 2 * (z.im * w.im) := by
          simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
        rw [this, Int.sub_emod, Int.mul_emod (z.re + z.im), hw]; omega
      rw [unitPrimary_eq_zero_of_even hw, unitPrimary_eq_zero_of_even hzw]; ring
    have hz_mod8 : (z.re ^ 2 + z.im ^ 2) % 8 = 1 ∨ (z.re ^ 2 + z.im ^ 2) % 8 = 5 := by
      have ha : z.re % 4 = 0 ∨ z.re % 4 = 1 ∨ z.re % 4 = 2 ∨ z.re % 4 = 3 := by omega
      have hb : z.im % 4 = 0 ∨ z.im % 4 = 1 ∨ z.im % 4 = 2 ∨ z.im % 4 = 3 := by omega
      have hsq : (z.re ^ 2 + z.im ^ 2) % 8 = ((z.re % 4) ^ 2 + (z.im % 4) ^ 2) % 8 := by
        set q1 := z.re / 4; set r1 := z.re % 4; set q2 := z.im / 4; set r2 := z.im % 4
        have h1 : z.re = 4 * q1 + r1 := by omega
        have h2 : z.im = 4 * q2 + r2 := by omega
        have h3 : z.re ^ 2 + z.im ^ 2 = r1 ^ 2 + r2 ^ 2 + 8 * (2 * q1 ^ 2 + q1 * r1 + 2 * q2 ^ 2 + q2 * r2) := by
          rw [h1, h2]; ring
        rw [h3]; omega
      rw [hsq]
      rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
        (rw [ha, hb]; omega)
    have hw_mod8 : (w.re ^ 2 + w.im ^ 2) % 8 = 1 ∨ (w.re ^ 2 + w.im ^ 2) % 8 = 5 := by
      have ha : w.re % 4 = 0 ∨ w.re % 4 = 1 ∨ w.re % 4 = 2 ∨ w.re % 4 = 3 := by omega
      have hb : w.im % 4 = 0 ∨ w.im % 4 = 1 ∨ w.im % 4 = 2 ∨ w.im % 4 = 3 := by omega
      have hsq : (w.re ^ 2 + w.im ^ 2) % 8 = ((w.re % 4) ^ 2 + (w.im % 4) ^ 2) % 8 := by
        set q1 := w.re / 4; set r1 := w.re % 4; set q2 := w.im / 4; set r2 := w.im % 4
        have h1 : w.re = 4 * q1 + r1 := by omega
        have h2 : w.im = 4 * q2 + r2 := by omega
        have h3 : w.re ^ 2 + w.im ^ 2 = r1 ^ 2 + r2 ^ 2 + 8 * (2 * q1 ^ 2 + q1 * r1 + 2 * q2 ^ 2 + q2 * r2) := by
          rw [h1, h2]; ring
        rw [h3]; omega
      rw [hsq]
      rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
        (rw [ha, hb]; omega)
    have hsign2 :
        (if ((z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2)) % 8 = 1 then (1 : ℂ) else -1) =
        (if (z.re ^ 2 + z.im ^ 2) % 8 = 1 then (1 : ℂ) else -1) *
        (if (w.re ^ 2 + w.im ^ 2) % 8 = 1 then (1 : ℂ) else -1) := by
      rw [Int.mul_emod]
      rcases hz_mod8 with h1 | h1 <;> rcases hw_mod8 with h2 | h2 <;>
        (rw [h1, h2]; norm_num)
    rw [hsign2]
    calc (if (z.re ^ 2 + z.im ^ 2) % 8 = 1 then (1 : ℂ) else -1) *
          (if (w.re ^ 2 + w.im ^ 2) % 8 = 1 then (1 : ℂ) else -1) *
          unitPrimary (z * w).re (z * w).im *
          ((jacobiSym (z.re ^ 2 + z.im ^ 2) (n / 2) : ℂ) * (jacobiSym (w.re ^ 2 + w.im ^ 2) (n / 2) : ℂ)) *
          gToC (z * w)
        = (if (z.re ^ 2 + z.im ^ 2) % 8 = 1 then (1 : ℂ) else -1) *
          (if (w.re ^ 2 + w.im ^ 2) % 8 = 1 then (1 : ℂ) else -1) *
          (unitPrimary (z * w).re (z * w).im * gToC (z * w)) *
          ((jacobiSym (z.re ^ 2 + z.im ^ 2) (n / 2) : ℂ) * (jacobiSym (w.re ^ 2 + w.im ^ 2) (n / 2) : ℂ)) := by ring
      _ = _ := by rw [unitPrimary_mul]; ring

/-- `psiN n u = 1` for all 4 Gaussian units `u ∈ {1, -1, i, -i}`. -/
lemma psiN_unit_eq_one (n : ℕ) {u : GaussianInt}
    (hu : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) :
    psiN n u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;>
    · unfold psiN chiN chi2Odd chi2Even unitPrimary gToC
      by_cases h : n % 2 = 1 <;> simp [h, jacobiSym.one_left]

/-- `psiN n` is invariant under multiplication by Gaussian units. -/
lemma psiN_mul_unit (n : ℕ) {u : GaussianInt}
    (hu : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) (z : GaussianInt) :
    psiN n (u * z) = psiN n z := by
  rw [psiN_mul, psiN_unit_eq_one n hu, one_mul]

end CongruentNumbers
