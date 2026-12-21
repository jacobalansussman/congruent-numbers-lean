import CongruentNumbers.HeckeCoeff

/-!
# Phase 2G (Part 1) — `heckeCoeff` Definition, Coprime Multiplicativity, and Growth Bound

Defines `heckeCoeff n k := (1 / 4) * ∑_{z.re² + z.im² = k} psiN n z`, proves:
- `heckeCoeff n k = ∑ z ∈ primarySet k, psiN n z` for odd `k` (and `0` for even `k`),
- `heckeCoeff_mul_coprime`: `Nat.Coprime k₁ k₂ → heckeCoeff n (k₁ * k₂) = heckeCoeff n k₁ * heckeCoeff n k₂`,
- `norm_heckeCoeff_le`: polynomial growth bound `‖heckeCoeff n k‖ ≤ (2 * k + 1)² * k`.
-/

namespace CongruentNumbers

open Complex Real

/-- A Gaussian integer `z` is *primary* if `z ≡ 1 (mod 2 + 2i)`. -/
def IsPrimary (z : GaussianInt) : Prop :=
  z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1

instance : DecidablePred IsPrimary := fun z => by unfold IsPrimary; infer_instance

/-- The 4 Gaussian units `{1, -1, i, -i}`. -/
def gUnits : Finset GaussianInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}

lemma mem_gUnits (u : GaussianInt) :
    u ∈ gUnits ↔ u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  simp [gUnits]

lemma gUnits_card : gUnits.card = 4 := by decide

lemma gUnits_star {u : GaussianInt} (hu : u ∈ gUnits) : star u ∈ gUnits := by
  rw [mem_gUnits] at hu ⊢; rcases hu with rfl | rfl | rfl | rfl <;> decide

lemma gUnits_mul {u v : GaussianInt} (hu : u ∈ gUnits) (hv : v ∈ gUnits) : u * v ∈ gUnits := by
  rw [mem_gUnits] at hu hv ⊢
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> decide

lemma gUnits_mul_star {u : GaussianInt} (hu : u ∈ gUnits) : u * star u = 1 := by
  rw [mem_gUnits] at hu; rcases hu with rfl | rfl | rfl | rfl <;> decide

lemma gNorm_natCast (k : ℕ) : gNorm (k : GaussianInt) = k * k := by
  apply Nat.cast_injective (R := ℤ)
  rw [gNorm_intCast]
  have hre : ((k : GaussianInt)).re = (k : ℤ) := by simp
  have him : ((k : GaussianInt)).im = 0 := by simp
  rw [hre, him]; push_cast; ring

lemma mul_star_eq_gNorm (d : GaussianInt) : d * star d = (gNorm d : GaussianInt) := by
  have hnorm : d.re ^ 2 + d.im ^ 2 = (gNorm d : ℤ) := (gNorm_intCast d).symm
  rcases d with ⟨dr, di⟩
  ext
  · change dr * dr + -1 * di * -di = ((gNorm ⟨dr, di⟩ : GaussianInt)).re
    have hre : ((gNorm ⟨dr, di⟩ : GaussianInt)).re = (gNorm ⟨dr, di⟩ : ℤ) := by simp
    rw [hre]; linarith
  · change dr * -di + di * dr = ((gNorm ⟨dr, di⟩ : GaussianInt)).im
    have him : ((gNorm ⟨dr, di⟩ : GaussianInt)).im = 0 := by simp
    rw [him]; ring

lemma add_emod_two_eq_norm (z : GaussianInt) :
    (z.re + z.im) % 2 = (gNorm z : ℤ) % 2 := by
  rw [gNorm_intCast]
  have h1 : z.re % 2 = 0 ∨ z.re % 2 = 1 := by omega
  have h2 : z.im % 2 = 0 ∨ z.im % 2 = 1 := by omega
  have hsq1 : (z.re ^ 2) % 2 = z.re % 2 := by
    rw [sq, Int.mul_emod]; rcases h1 with h | h <;> rw [h] <;> norm_num
  have hsq2 : (z.im ^ 2) % 2 = z.im % 2 := by
    rw [sq, Int.mul_emod]; rcases h2 with h | h <;> rw [h] <;> norm_num
  omega

lemma isUnit_gaussianInt_iff (u : GaussianInt) : IsUnit u ↔ u ∈ gUnits := by
  constructor
  · rintro ⟨⟨v, w, hvw, _⟩, rfl⟩
    have hn : gNorm v * gNorm w = 1 := by rw [← gNorm_mul, hvw]; decide
    have hv1 : gNorm v = 1 := Nat.eq_one_of_mul_eq_one_right hn
    have hv : v.re ^ 2 + v.im ^ 2 = 1 := by
      have := gNorm_intCast v; rw [hv1] at this; exact_mod_cast this.symm
    have hre : v.re = -1 ∨ v.re = 0 ∨ v.re = 1 := by
      have : v.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg v.im]
      have : -1 ≤ v.re := by nlinarith
      have : v.re ≤ 1 := by nlinarith
      omega
    have him : v.im = -1 ∨ v.im = 0 ∨ v.im = 1 := by
      have : v.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg v.re]
      have : -1 ≤ v.im := by nlinarith
      have : v.im ≤ 1 := by nlinarith
      omega
    rw [mem_gUnits]
    rcases hre with h1 | h1 | h1 <;> rcases him with h2 | h2 | h2
    · rw [h1, h2] at hv; norm_num at hv
    · right; left; ext <;> assumption
    · rw [h1, h2] at hv; norm_num at hv
    · right; right; right; ext <;> assumption
    · rw [h1, h2] at hv; norm_num at hv
    · right; right; left; ext <;> assumption
    · rw [h1, h2] at hv; norm_num at hv
    · left; ext <;> assumption
    · rw [h1, h2] at hv; norm_num at hv
  · intro hu
    exact isUnit_iff_exists_inv.mpr ⟨star u, gUnits_mul_star hu⟩

lemma gNorm_eq_one_iff (u : GaussianInt) : gNorm u = 1 ↔ u ∈ gUnits := by
  constructor
  · intro h1
    have hmul : u * star u = 1 := by rw [mul_star_eq_gNorm, h1]; norm_cast
    exact (isUnit_gaussianInt_iff u).mp (isUnit_iff_exists_inv.mpr ⟨star u, hmul⟩)
  · intro hu; rw [mem_gUnits] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> decide

lemma isPrimary_one : IsPrimary (1 : GaussianInt) := by decide

lemma isPrimary_mul {z w : GaussianInt} (hz : IsPrimary z) (hw : IsPrimary w) :
    IsPrimary (z * w) := by
  refine ⟨?_, ?_, ?_⟩
  · have hre : (z * w).re = z.re * w.re - z.im * w.im := by simp only [Zsqrtd.re_mul]; ring
    rw [hre]
    have h1 : (z.re * w.re) % 2 = 1 := by rw [Int.mul_emod, hz.1, hw.1]; norm_num
    have h2 : (z.im * w.im) % 2 = 0 := by rw [Int.mul_emod, hz.2.1, hw.2.1]; norm_num
    omega
  · simp only [Zsqrtd.im_mul]
    have h1 : (z.re * w.im) % 2 = 0 := by rw [Int.mul_emod, hz.1, hw.2.1]; norm_num
    have h2 : (z.im * w.re) % 2 = 0 := by rw [Int.mul_emod, hz.2.1, hw.1]; norm_num
    omega
  · have h4 : (z.im * w.im) % 4 = 0 := by
      obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hz.2.1
      obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hw.2.1
      rw [ha, hb, show 2 * a * (2 * b) = 4 * (a * b) by ring]; omega
    have hprod : (z * w).re + (z * w).im = (z.re + z.im) * (w.re + w.im) - 2 * (z.im * w.im) := by
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
    rw [hprod]
    have hmul : ((z.re + z.im) * (w.re + w.im)) % 4 = 1 := by
      rw [Int.mul_emod, hz.2.2, hw.2.2]; norm_num
    omega

lemma unit_eq_one_of_isPrimary {u z : GaussianInt} (hu : u ∈ gUnits)
    (hz : IsPrimary z) (huz : IsPrimary (u * z)) : u = 1 := by
  rcases hz with ⟨hz1, hz2, hz3⟩
  rcases huz with ⟨h1, h2, h3⟩
  rw [mem_gUnits] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2 h3; omega
  · exfalso; simp only [Zsqrtd.re_mul] at h1; omega
  · exfalso; simp only [Zsqrtd.re_mul] at h1; omega

lemma exists_unique_primary_unit {z : GaussianInt} (hodd : (z.re + z.im) % 2 = 1) :
    ∃! u ∈ gUnits, IsPrimary (u * z) := by
  obtain ⟨u, hu, hspec⟩ := unitPrimary_mul_gToC z
  have huG : u ∈ gUnits := (mem_gUnits u).mpr hu
  obtain ⟨_, h1, h2, h3⟩ := hspec hodd
  refine ⟨u, ⟨huG, h1, h2, h3⟩, fun v ⟨hv, hvP⟩ => ?_⟩
  have hrel : (v * star u) * (u * z) = v * z := by
    calc (v * star u) * (u * z) = v * (u * star u) * z := by ring
      _ = v * z := by rw [gUnits_mul_star huG, mul_one]
  have h1' : v * star u = 1 :=
    unit_eq_one_of_isPrimary (gUnits_mul hv (gUnits_star huG)) ⟨h1, h2, h3⟩ (hrel.symm ▸ hvP)
  calc v = v * (u * star u) := by rw [gUnits_mul_star huG, mul_one]
    _ = (v * star u) * u := by ring
    _ = u := by rw [h1', one_mul]

lemma isPrimary_of_mul_left {z w : GaussianInt} (hz : IsPrimary z) (hzw : IsPrimary (z * w)) :
    IsPrimary w := by
  have hw_odd : (w.re + w.im) % 2 = 1 := by
    have hpar : ((z * w).re + (z * w).im) % 2 = ((z.re + z.im) * (w.re + w.im)) % 2 := by
      have : (z * w).re + (z * w).im = (z.re + z.im) * (w.re + w.im) - 2 * (z.im * w.im) := by
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      rw [this]; omega
    have hzw1 : ((z * w).re + (z * w).im) % 2 = 1 := by have := hzw.1; have := hzw.2.1; omega
    have hz1 : (z.re + z.im) % 2 = 1 := by have := hz.1; have := hz.2.1; omega
    rw [hzw1, Int.mul_emod, hz1, one_mul] at hpar; omega
  obtain ⟨u, ⟨hu, huw⟩, _⟩ := exists_unique_primary_unit hw_odd
  have h1 : u = 1 := unit_eq_one_of_isPrimary hu hzw (by
    rw [show u * (z * w) = z * (u * w) by ring]; exact isPrimary_mul hz huw)
  rwa [h1, one_mul] at huw

/-- Finite set of all Gaussian integers of norm `k`. -/
noncomputable def gNormSet (k : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)).map
    ⟨fun p => (⟨p.1, p.2⟩ : GaussianInt), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩).filter
      (fun z => gNorm z = k)

lemma mem_gNormSet {k : ℕ} {z : GaussianInt} : z ∈ gNormSet k ↔ gNorm z = k := by
  simp only [gNormSet, Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_Icc,
    Prod.exists, and_iff_right_iff_imp]
  intro hk
  refine ⟨z.re, z.im, ?_, by cases z; rfl⟩
  have hsq : z.re ^ 2 + z.im ^ 2 = (k : ℤ) := by rw [← gNorm_intCast, hk]
  have hre : z.re ^ 2 ≤ (k : ℤ) := by nlinarith [sq_nonneg z.im]
  have him : z.im ^ 2 ≤ (k : ℤ) := by nlinarith [sq_nonneg z.re]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Finite set of all primary Gaussian integers of norm `k`. -/
noncomputable def primarySet (k : ℕ) : Finset GaussianInt := (gNormSet k).filter IsPrimary

lemma mem_primarySet {k : ℕ} {z : GaussianInt} :
    z ∈ primarySet k ↔ gNorm z = k ∧ IsPrimary z := by
  simp only [primarySet, Finset.mem_filter, mem_gNormSet]

/-- The `k`-th Dirichlet coefficient of the congruent-number CM Hecke L-function. -/
noncomputable def heckeCoeff (n k : ℕ) : ℂ :=
  (1 / 4 : ℂ) * ∑ z ∈ gNormSet k, psiN n z

lemma heckeCoeff_zero (n : ℕ) : heckeCoeff n 0 = 0 := by
  unfold heckeCoeff
  have hsum : ∑ z ∈ gNormSet 0, psiN n z = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [mem_gNormSet] at hz
    have hsq : z.re ^ 2 + z.im ^ 2 = 0 := by rw [← gNorm_intCast, hz]; rfl
    have hz0 : z = 0 := by ext <;> (change _ = (0 : ℤ); nlinarith [sq_nonneg z.re, sq_nonneg z.im])
    rw [hz0]; unfold psiN gToC; simp
  rw [hsum, mul_zero]

lemma heckeCoeff_eq_zero_of_even (n : ℕ) {k : ℕ} (hk : 2 ∣ k) : heckeCoeff n k = 0 := by
  unfold heckeCoeff
  have hsum : ∑ z ∈ gNormSet k, psiN n z = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [mem_gNormSet] at hz
    have hev : (z.re + z.im) % 2 = 0 := by
      rw [add_emod_two_eq_norm, hz]; obtain ⟨m, rfl⟩ := hk; omega
    unfold psiN chiN chi2Odd chi2Even
    split_ifs <;> simp [unitPrimary_eq_zero_of_even hev]
  rw [hsum, mul_zero]

lemma heckeCoeff_eq_sum_primary (n : ℕ) {k : ℕ} (hk : k % 2 = 1) :
    heckeCoeff n k = ∑ z ∈ primarySet k, psiN n z := by
  unfold heckeCoeff
  have hsum : ∑ z ∈ gNormSet k, psiN n z = 4 * ∑ w ∈ primarySet k, psiN n w := by
    have hbij : ∑ z ∈ gNormSet k, psiN n z =
        ∑ p ∈ gUnits ×ˢ primarySet k, psiN n (p.1 * p.2) := by
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨u, w⟩ h
        simp only [Finset.mem_product, mem_primarySet] at h
        rw [mem_gNormSet, gNorm_mul, (gNorm_eq_one_iff u).mpr h.1, one_mul, h.2.1]
      · rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ heq
        simp only [Finset.mem_product, mem_primarySet] at h₁ h₂
        have hrel : (star u₁ * u₂) * w₂ = w₁ := by
          calc (star u₁ * u₂) * w₂ = star u₁ * (u₂ * w₂) := by ring
            _ = star u₁ * (u₁ * w₁) := by rw [heq]
            _ = (u₁ * star u₁) * w₁ := by ring
            _ = w₁ := by rw [gUnits_mul_star h₁.1, one_mul]
        have h1' : star u₁ * u₂ = 1 :=
          unit_eq_one_of_isPrimary (gUnits_mul (gUnits_star h₁.1) h₂.1) h₂.2.2 (hrel.symm ▸ h₁.2.2)
        have hu_eq : u₁ = u₂ := by
          calc u₁ = u₁ * (star u₁ * u₂) := by rw [h1', mul_one]
            _ = (u₁ * star u₁) * u₂ := by ring
            _ = u₂ := by rw [gUnits_mul_star h₁.1, one_mul]
        exact Prod.ext hu_eq (by rw [← hrel, h1', one_mul])
      · intro z hz
        rw [mem_gNormSet] at hz
        have hodd : (z.re + z.im) % 2 = 1 := by rw [add_emod_two_eq_norm, hz]; omega
        obtain ⟨u, ⟨hu, huP⟩, _⟩ := exists_unique_primary_unit hodd
        refine ⟨(star u, u * z),
          Finset.mem_product.mpr ⟨gUnits_star hu, mem_primarySet.mpr ⟨?_, huP⟩⟩, ?_⟩
        · rw [gNorm_mul, (gNorm_eq_one_iff u).mpr hu, one_mul, hz]
        · calc star u * (u * z) = (u * star u) * z := by ring
            _ = z := by rw [gUnits_mul_star hu, one_mul]
    rw [hbij, Finset.sum_product]
    have hconst : ∀ u ∈ gUnits, ∑ w ∈ primarySet k, psiN n (u * w) =
        ∑ w ∈ primarySet k, psiN n w := fun u hu =>
      Finset.sum_congr rfl fun w _ => psiN_mul_unit n ((mem_gUnits u).mp hu) w
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, gUnits_card, nsmul_eq_mul]; norm_num
  rw [hsum]; ring

lemma heckeCoeff_one (n : ℕ) : heckeCoeff n 1 = 1 := by
  rw [heckeCoeff_eq_sum_primary n (by norm_num)]
  have hp1 : primarySet 1 = {1} := by
    ext z; rw [mem_primarySet, Finset.mem_singleton, gNorm_eq_one_iff]
    exact ⟨fun ⟨hu, hP⟩ => unit_eq_one_of_isPrimary hu isPrimary_one (by simpa using hP),
      fun h => h ▸ ⟨by decide, isPrimary_one⟩⟩
  rw [hp1, Finset.sum_singleton]
  exact psiN_unit_eq_one n (Or.inl rfl)

/-- Key Bézout factorization: every primary `z` of norm `k₁ * k₂` (coprime) splits
as `z = z₁ * z₂` with `z₁ ∈ primarySet k₁`, `z₂ ∈ primarySet k₂`. -/
lemma primary_factor_coprime {k₁ k₂ : ℕ} (hcop : Nat.Coprime k₁ k₂)
    (hk₁ : k₁ % 2 = 1) (_hk₂ : k₂ % 2 = 1) {z : GaussianInt} (hz : z ∈ primarySet (k₁ * k₂)) :
    ∃ z₁ ∈ primarySet k₁, ∃ z₂ ∈ primarySet k₂, z₁ * z₂ = z := by
  rw [mem_primarySet] at hz
  let d : GaussianInt := EuclideanDomain.gcd z (k₁ : GaussianInt)
  obtain ⟨w, hw⟩ := EuclideanDomain.gcd_dvd_left z (k₁ : GaussianInt)
  obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_right z (k₁ : GaussianInt)
  have hd_dvd_k1k2 : gNorm d ∣ k₁ * k₂ := by
    rw [← hz.1, hw, gNorm_mul]; exact dvd_mul_right _ _
  have hd_dvd_k1sq : gNorm d ∣ k₁ * k₁ := by
    rw [← gNorm_natCast k₁, hc, gNorm_mul]; exact dvd_mul_right _ _
  have hcop_d_k2 : Nat.Coprime (gNorm d) k₂ :=
    (hcop.mul_left hcop).coprime_dvd_left hd_dvd_k1sq
  obtain ⟨m, hm⟩ := hcop_d_k2.dvd_of_dvd_mul_right hd_dvd_k1k2
  have hNd_pos : 0 < gNorm d := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hm; omega
  have hd_ne0 : d ≠ 0 := fun h0 => by rw [h0] at hNd_pos; exact absurd hNd_pos (by decide)
  have hNw : gNorm w = m * k₂ := Nat.eq_of_mul_eq_mul_left hNd_pos (by
    rw [← gNorm_mul, ← hw, hz.1, hm]; ring)
  have hc_eq : c = star d * (m : GaussianInt) := mul_left_cancel₀ hd_ne0 (by
    rw [← hc, ← mul_assoc, mul_star_eq_gNorm]; norm_cast)
  set a := EuclideanDomain.gcdA z (k₁ : GaussianInt)
  set b := EuclideanDomain.gcdB z (k₁ : GaussianInt)
  have hbez : w * a + (m : GaussianInt) * (star d * b) = 1 := mul_left_cancel₀ hd_ne0 (by
    calc d * (w * a + (m : GaussianInt) * (star d * b))
        = (d * w) * a + (d * (star d * (m : GaussianInt))) * b := by ring
      _ = z * a + (k₁ : GaussianInt) * b := by rw [← hw, ← hc_eq, ← hc]
      _ = d := (EuclideanDomain.gcd_eq_gcd_ab z (k₁ : GaussianInt)).symm
      _ = d * 1 := (mul_one d).symm)
  have hbez_star : star w * star a + (m : GaussianInt) * star (star d * b) = 1 := by
    have := congrArg star hbez; simpa [star_add, star_mul'] using this
  have hw_star : w * star w = (m : GaussianInt) * (k₂ : GaussianInt) := by
    rw [mul_star_eq_gNorm, hNw]; push_cast; rfl
  have hm_dvd_one : (m : GaussianInt) ∣ 1 := by
    have hmul : (w * a + (m : GaussianInt) * (star d * b)) *
        (star w * star a + (m : GaussianInt) * star (star d * b)) = 1 := by
      rw [hbez, hbez_star, mul_one]
    refine ⟨(k₂ : GaussianInt) * (a * star a) + w * a * star (star d * b) +
      star d * b * (star w * star a) + (m : GaussianInt) * (star d * b * star (star d * b)), ?_⟩
    rw [← hmul]
    calc (w * a + (m : GaussianInt) * (star d * b)) *
          (star w * star a + (m : GaussianInt) * star (star d * b))
        = (w * star w) * (a * star a) + (m : GaussianInt) * (w * a * star (star d * b) +
            star d * b * (star w * star a) +
            (m : GaussianInt) * (star d * b * star (star d * b))) := by ring
      _ = _ := by rw [hw_star]; ring
  have hm1 : m = 1 := by
    obtain ⟨q, hq⟩ := hm_dvd_one
    have h1 : gNorm (m : GaussianInt) = 1 := Nat.eq_one_of_mul_eq_one_right (by
      have := congrArg gNorm hq; rw [gNorm_mul] at this
      simpa [show gNorm (1 : GaussianInt) = 1 by decide] using this.symm)
    rw [gNorm_natCast] at h1; nlinarith
  have hNd_eq : gNorm d = k₁ := by rw [hm, hm1, mul_one]
  have hNw_eq : gNorm w = k₂ := by rw [hNw, hm1, one_mul]
  have hd_odd : (d.re + d.im) % 2 = 1 := by rw [add_emod_two_eq_norm, hNd_eq]; omega
  obtain ⟨u, ⟨hu, huP⟩, _⟩ := exists_unique_primary_unit hd_odd
  have hprod : (u * d) * (star u * w) = z := by
    calc (u * d) * (star u * w) = (u * star u) * (d * w) := by ring
      _ = z := by rw [gUnits_mul_star hu, one_mul, ← hw]
  refine ⟨u * d, mem_primarySet.mpr ⟨?_, huP⟩, star u * w,
    mem_primarySet.mpr ⟨?_, isPrimary_of_mul_left huP (hprod.symm ▸ hz.2)⟩, hprod⟩
  · rw [gNorm_mul, (gNorm_eq_one_iff u).mpr hu, one_mul, hNd_eq]
  · rw [gNorm_mul, gNorm_star, (gNorm_eq_one_iff u).mpr hu, one_mul, hNw_eq]

/-- Coprime multiplicativity of `heckeCoeff n`. -/
theorem heckeCoeff_mul_coprime (n : ℕ) {k₁ k₂ : ℕ} (hcop : Nat.Coprime k₁ k₂) :
    heckeCoeff n (k₁ * k₂) = heckeCoeff n k₁ * heckeCoeff n k₂ := by
  by_cases h1 : 2 ∣ k₁
  · rw [heckeCoeff_eq_zero_of_even n h1, heckeCoeff_eq_zero_of_even n (dvd_mul_of_dvd_left h1 k₂), zero_mul]
  by_cases h2 : 2 ∣ k₂
  · rw [heckeCoeff_eq_zero_of_even n h2, heckeCoeff_eq_zero_of_even n (dvd_mul_of_dvd_right h2 k₁), mul_zero]
  have hk₁ : k₁ % 2 = 1 := by omega
  have hk₂ : k₂ % 2 = 1 := by omega
  have hk₁₂ : (k₁ * k₂) % 2 = 1 := by rw [Nat.mul_mod, hk₁, hk₂]
  rw [heckeCoeff_eq_sum_primary n hk₁₂, heckeCoeff_eq_sum_primary n hk₁,
    heckeCoeff_eq_sum_primary n hk₂, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun p _ => (psiN_mul n p.1 p.2).symm)
  · rintro ⟨z₁, z₂⟩ hp
    simp only [Finset.mem_product, mem_primarySet] at hp
    exact mem_primarySet.mpr ⟨by rw [gNorm_mul, hp.1.1, hp.2.1], isPrimary_mul hp.1.2 hp.2.2⟩
  · rintro ⟨z₁, z₂⟩ hp ⟨w₁, w₂⟩ hq heq
    simp only [Finset.mem_product, mem_primarySet] at hp hq
    let g := EuclideanDomain.gcd z₁ w₂
    have hg1 : gNorm g ∣ k₁ := by
      obtain ⟨q, hq'⟩ := EuclideanDomain.gcd_dvd_left z₁ w₂
      rw [← hp.1.1, hq', gNorm_mul]; exact dvd_mul_right _ _
    have hg2 : gNorm g ∣ k₂ := by
      obtain ⟨q, hq'⟩ := EuclideanDomain.gcd_dvd_right z₁ w₂
      rw [← hq.2.1, hq', gNorm_mul]; exact dvd_mul_right _ _
    have hgU : g ∈ gUnits :=
      (gNorm_eq_one_iff g).mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg1 hg2))
    have hcop_g : IsCoprime z₁ w₂ := by
      obtain ⟨u, hu⟩ := (isUnit_gaussianInt_iff g).mpr hgU
      refine ⟨EuclideanDomain.gcdA z₁ w₂ * (u⁻¹ : GaussianIntˣ),
        EuclideanDomain.gcdB z₁ w₂ * (u⁻¹ : GaussianIntˣ), ?_⟩
      calc EuclideanDomain.gcdA z₁ w₂ * ↑u⁻¹ * z₁ + EuclideanDomain.gcdB z₁ w₂ * ↑u⁻¹ * w₂
          = (z₁ * EuclideanDomain.gcdA z₁ w₂ + w₂ * EuclideanDomain.gcdB z₁ w₂) * ↑u⁻¹ := by ring
        _ = g * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = 1 := by rw [← hu]; exact Units.mul_inv u
    dsimp only at heq
    obtain ⟨u, hu⟩ := hcop_g.dvd_of_dvd_mul_right ⟨z₂, by rw [← heq]⟩
    have hk1_pos : 0 < k₁ := by omega
    have hu1 : gNorm u = 1 := Nat.eq_of_mul_eq_mul_left (hp.1.1.symm ▸ hk1_pos) (by
      rw [← gNorm_mul, ← hu, hq.1.1, hp.1.1, mul_one])
    have hu_eq : u = 1 := unit_eq_one_of_isPrimary ((gNorm_eq_one_iff u).mp hu1) hp.1.2
      (by rw [mul_comm, ← hu]; exact hq.1.2)
    have hz1_eq : z₁ = w₁ := by rw [hu, hu_eq, mul_one]
    have hz1_ne0 : z₁ ≠ 0 := fun h0 => by
      have h := hp.1.1; rw [h0, show gNorm (0 : GaussianInt) = 0 by decide] at h; omega
    exact Prod.ext hz1_eq (mul_left_cancel₀ hz1_ne0 (by rw [heq, hz1_eq]))
  · intro z hz
    obtain ⟨z₁, hz₁, z₂, hz₂, hprod⟩ := primary_factor_coprime hcop hk₁ hk₂ hz
    exact ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hprod⟩

lemma norm_jacobiSym_le_one (a : ℤ) (m : ℕ) : ‖(jacobiSym a m : ℂ)‖ ≤ 1 := by
  by_cases h : a.gcd m = 1
  · rcases jacobiSym.eq_one_or_neg_one h with h1 | h1 <;> simp [h1]
  · by_cases hm : m = 0
    · simp [hm, jacobiSym.zero_right]
    · rw [jacobiSym.eq_zero_iff.mpr ⟨hm, h⟩]; simp

lemma norm_chiN_le_one (n : ℕ) (a b : ℤ) : ‖chiN n a b‖ ≤ 1 := by
  have hu : ‖unitPrimary a b‖ ≤ 1 := by
    unfold unitPrimary; split_ifs <;> simp
  unfold chiN
  split_ifs
  · unfold chi2Odd; rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu |>.trans (norm_jacobiSym_le_one _ _)
  · unfold chi2Even; rw [norm_mul, norm_mul]
    have h1 : ‖if (a ^ 2 + b ^ 2) % 8 = 1 then (1 : ℂ) else -1‖ ≤ 1 := by split_ifs <;> simp
    have h2 : ‖if (a ^ 2 + b ^ 2) % 8 = 1 then (1 : ℂ) else -1‖ * ‖unitPrimary a b‖ ≤ 1 :=
      mul_le_of_le_one_left (norm_nonneg _) h1 |>.trans hu
    exact mul_le_of_le_one_left (norm_nonneg _) h2 |>.trans (norm_jacobiSym_le_one _ _)

/-- Elementary polynomial bound on `‖heckeCoeff n k‖` for absolute convergence on `Re s > 4`. -/
lemma norm_heckeCoeff_le (n k : ℕ) :
    ‖heckeCoeff n k‖ ≤ (2 * (k : ℝ) + 1) ^ 2 * (k : ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp [heckeCoeff_zero]
  unfold heckeCoeff
  rw [norm_mul]
  have h14 : ‖(1 / 4 : ℂ)‖ ≤ 1 := by norm_num
  have hterm : ∀ z ∈ gNormSet k, ‖psiN n z‖ ≤ (k : ℝ) := by
    intro z hz; rw [mem_gNormSet] at hz
    unfold psiN; rw [norm_mul]
    have hg : ‖gToC z‖ ≤ (k : ℝ) := by
      have hnsq : ‖gToC z‖ ^ 2 = (k : ℝ) := by
        rw [Complex.sq_norm]
        have h2 : Complex.normSq (gToC z) = ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) := by
          unfold gToC; simp [Complex.normSq_apply]; ring
        rw [h2, ← gNorm_intCast, hz]; norm_cast
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      nlinarith [norm_nonneg (gToC z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_chiN_le_one n z.re z.im) |>.trans hg
  have hsum : ‖∑ z ∈ gNormSet k, psiN n z‖ ≤ ((gNormSet k).card : ℝ) * (k : ℝ) := by
    calc ‖∑ z ∈ gNormSet k, psiN n z‖
        ≤ ∑ z ∈ gNormSet k, ‖psiN n z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ gNormSet k, (k : ℝ) := Finset.sum_le_sum hterm
      _ = ((gNormSet k).card : ℝ) * (k : ℝ) := by simp
  have hcard : ((gNormSet k).card : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
    have hc : (gNormSet k).card ≤ (2 * k + 1) ^ 2 := by
      calc (gNormSet k).card
          ≤ ((Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)).map _).card :=
            Finset.card_filter_le _ _
        _ = (Finset.Icc (-(k : ℤ)) (k : ℤ)).card * (Finset.Icc (-(k : ℤ)) (k : ℤ)).card := by
            rw [Finset.card_map, Finset.card_product]
        _ = (2 * k + 1) ^ 2 := by
            rw [Int.card_Icc]; have : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
            rw [this, sq]
    exact_mod_cast hc
  calc ‖(1 / 4 : ℂ)‖ * ‖∑ z ∈ gNormSet k, psiN n z‖
      ≤ 1 * (((gNormSet k).card : ℝ) * (k : ℝ)) := by gcongr
    _ = ((gNormSet k).card : ℝ) * (k : ℝ) := one_mul _
    _ ≤ (2 * (k : ℝ) + 1) ^ 2 * (k : ℝ) := by gcongr

end CongruentNumbers
