import CongruentNumbers.HeckePointCount

/-!
# Quartic characters and Gauss sum norms

`gToC` embeds Gaussian integers into the complex numbers.
When the prime is one modulo four, `exists_quartic_char` constructs
a character on the residue field with value zero at zero.
Its square is the quadratic character.

`gaussSum_char_normSq` gives a norm identity for the Gauss sum.
The Jacobi sum, its primary associate and the trace formula are in `QuarticJacobi`.
-/

namespace CongruentNumbers

open Complex Real

/-- Embed `ℤ[i]` into `ℂ`. -/
noncomputable def gToC (z : GaussianInt) : ℂ := (z.re : ℂ) + (z.im : ℂ) * Complex.I

lemma gToC_add (z w : GaussianInt) : gToC (z + w) = gToC z + gToC w := by
  simp only [gToC, Zsqrtd.re_add, Zsqrtd.im_add]; push_cast; ring

lemma gToC_mul (z w : GaussianInt) : gToC (z * w) = gToC z * gToC w := by
  simp only [gToC, Zsqrtd.re_mul, Zsqrtd.im_mul]; push_cast
  linear_combination -(z.im : ℂ) * (w.im : ℂ) * Complex.I_sq

lemma gToC_zero : gToC 0 = 0 := by simp [gToC]
lemma gToC_one : gToC 1 = 1 := by simp [gToC]
lemma gToC_neg (z : GaussianInt) : gToC (-z) = -gToC z := by
  simp only [gToC, Zsqrtd.re_neg, Zsqrtd.im_neg]; push_cast; ring

lemma gToC_intCast (k : ℤ) : gToC (k : GaussianInt) = (k : ℂ) := by
  simp [gToC]

lemma gToC_star (z : GaussianInt) : star (gToC z) = gToC (star z) := by
  rcases z with ⟨zr, zi⟩
  simp [gToC]

lemma gToC_mul_star (z : GaussianInt) : gToC z * star (gToC z) = ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℂ) := by
  rw [gToC_star, ← gToC_mul]
  have h : z * star z = ⟨z.re ^ 2 + z.im ^ 2, 0⟩ := by
    rcases z with ⟨zr, zi⟩
    ext <;> simp <;> ring
  rw [h]; simp [gToC]

/-- Existence of a quartic character `χ₄ : ZMod p → ℤ[i]` when `p ≡ 1 (mod 4)`. -/
lemma exists_quartic_char {p : ℕ} [Fact p.Prime] (hp1 : p % 4 = 1) :
    ∃ χ : ZMod p → GaussianInt,
      χ 0 = 0 ∧
      (∀ x y, χ (x * y) = χ x * χ y) ∧
      (∀ x, χ x ^ 2 = (quadraticChar (ZMod p) x : GaussianInt)) ∧
      (∀ x, x ≠ 0 → χ x * star (χ x) = 1) ∧
      (∃ x, χ x = ⟨0, 1⟩) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  -- Define χ(g^k) = I^k where I = ⟨0, 1⟩ ∈ ℤ[i]
  let iG : GaussianInt := ⟨0, 1⟩
  have hi4 : iG ^ 4 = 1 := by ext <;> decide
  have hi_star : iG * star iG = 1 := by ext <;> decide
  have hex : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u := fun u => by
    have hmem : u ∈ Subgroup.zpowers g := hg u
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨m, hm⟩ := hmem
    have hord_pos : 0 < orderOf g := by rw [hord]; have := hp.two_le; omega
    refine ⟨(m % (orderOf g : ℤ)).toNat, ?_⟩
    have h1 : g ^ (m % (orderOf g : ℤ)) = g ^ m := by
      have hdiv : m = (orderOf g : ℤ) * (m / (orderOf g : ℤ)) + m % (orderOf g : ℤ) :=
        (Int.mul_ediv_add_emod m (orderOf g : ℤ)).symm
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
    rw [← hm, ← h1]
    have hnn : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  have hwell : ∀ k₁ k₂ : ℕ, g ^ k₁ = g ^ k₂ → iG ^ k₁ = iG ^ k₂ := by
    intro k₁ k₂ h
    have hdvd_ord : orderOf g ∣ (if k₁ ≤ k₂ then k₂ - k₁ else k₁ - k₂) := by
      split_ifs with hle
      · rw [orderOf_dvd_iff_pow_eq_one]
        have h1 : g ^ k₁ * g ^ (k₂ - k₁) = g ^ k₁ * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, h]
        exact mul_left_cancel h1
      · rw [orderOf_dvd_iff_pow_eq_one]
        have h1 : g ^ k₂ * g ^ (k₁ - k₂) = g ^ k₂ * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_not_ge hle), mul_one, h.symm]
        exact mul_left_cancel h1
    have h4dvd : 4 ∣ orderOf g := by rw [hord]; omega
    have h4 : 4 ∣ (if k₁ ≤ k₂ then k₂ - k₁ else k₁ - k₂) := dvd_trans h4dvd hdvd_ord
    split_ifs at h4 with hle
    · obtain ⟨t, ht⟩ := h4
      have hk : k₂ = k₁ + 4 * t := by omega
      rw [hk, pow_add, pow_mul, hi4, one_pow, mul_one]
    · obtain ⟨t, ht⟩ := h4
      have hk : k₁ = k₂ + 4 * t := by omega
      rw [hk, pow_add, pow_mul, hi4, one_pow, mul_one]
  let χ : ZMod p → GaussianInt := fun x =>
    if hx : x = 0 then 0 else iG ^ (Classical.choose (hex (Units.mk0 x hx)))
  have hχ_pow : ∀ k : ℕ, χ ((g ^ k : (ZMod p)ˣ) : ZMod p) = iG ^ k := fun k => by
    unfold χ
    have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
    simp only [hne, ↓reduceDIte]
    have hu : Units.mk0 ((g ^ k : (ZMod p)ˣ) : ZMod p) hne = g ^ k := by ext; rfl
    exact hwell _ k (by rw [Classical.choose_spec (hex _), hu])
  refine ⟨χ, by simp [χ], ?_, ?_, ?_, ⟨(g : ZMod p), by simpa using hχ_pow 1⟩⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp [χ]
    by_cases hy : y = 0
    · subst hy; simp [χ]
    obtain ⟨k₁, hk₁⟩ := hex (Units.mk0 x hx)
    obtain ⟨k₂, hk₂⟩ := hex (Units.mk0 y hy)
    have hx' : x = ((g ^ k₁ : (ZMod p)ˣ) : ZMod p) := by rw [hk₁]; rfl
    have hy' : y = ((g ^ k₂ : (ZMod p)ˣ) : ZMod p) := by rw [hk₂]; rfl
    have hxy' : x * y = ((g ^ (k₁ + k₂) : (ZMod p)ˣ) : ZMod p) := by
      rw [hx', hy', pow_add, Units.val_mul]
    rw [hxy', hχ_pow, hx', hy', hχ_pow, hχ_pow, pow_add]
  · intro x
    by_cases hx : x = 0
    · subst hx; simp [χ]
    obtain ⟨k, hk⟩ := hex (Units.mk0 x hx)
    have hx' : x = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by rw [hk]; rfl
    rw [hx', hχ_pow]
    have hsq_iff : IsSquare (((g ^ k : (ZMod p)ˣ) : ZMod p)) ↔ Even k := by
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h => Units.ne_zero (g ^ k) (by rw [hr, h, mul_zero])
        obtain ⟨j, hj⟩ := hex (Units.mk0 r hr0)
        have hpow : g ^ k = g ^ (2 * j) := by
          ext; rw [two_mul, pow_add, Units.val_mul]
          have hr' : r = ((g ^ j : (ZMod p)ˣ) : ZMod p) := by rw [hj]; rfl
          rw [hr, hr']
        have h2 : 2 ∣ orderOf g := by rw [hord]; omega
        have hdvd : 2 ∣ (if k ≤ 2 * j then 2 * j - k else k - 2 * j) := by
          refine dvd_trans h2 ?_
          split_ifs with hle
          · rw [orderOf_dvd_iff_pow_eq_one]
            exact mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hpow])
          · rw [orderOf_dvd_iff_pow_eq_one]
            exact mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' (le_of_not_ge hle), mul_one, hpow.symm])
        rw [Nat.even_iff]; split_ifs at hdvd <;> omega
      · rintro ⟨j, hj⟩
        refine ⟨((g ^ j : (ZMod p)ˣ) : ZMod p), ?_⟩
        rw [hj, pow_add, Units.val_mul]
    have hi2 : iG ^ 2 = (-1 : GaussianInt) := by ext <;> decide
    have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
    rw [quadraticChar_apply, quadraticCharFun, ite_eq_right_iff.mpr (fun h => False.elim (hne h))]
    by_cases hev : Even k
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h (hsq_iff.mpr hev)))]
      obtain ⟨j, rfl⟩ := hev
      rw [← two_mul, ← pow_mul, show 2 * j * 2 = 4 * j by ring, pow_mul, hi4, one_pow]; simp
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hev (hsq_iff.mp h)))]
      obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hev
      rw [pow_add, pow_one, mul_pow, ← pow_mul, mul_comm (2 * j) 2, show 2 * (2 * j) = 4 * j by ring,
        pow_mul, hi4, one_pow, one_mul, hi2]; simp
  · intro x hx
    obtain ⟨k, hk⟩ := hex (Units.mk0 x hx)
    have hx' : x = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by rw [hk]; rfl
    rw [hx', hχ_pow, star_pow, ← mul_pow, hi_star, one_pow]

/-- Norm squared of any nontrivial multiplicative character's 1D Gauss sum equals `p`. -/
lemma gaussSum_char_normSq {p : ℕ} [Fact p.Prime] (χ : ZMod p → ℂ)
    (h0 : χ 0 = 0) (hmul : ∀ x y, χ (x * y) = χ x * χ y)
    (hstar : ∀ x, x ≠ 0 → χ x * star (χ x) = 1) (hsum : ∑ x : ZMod p, χ x = 0) :
    (∑ x : ZMod p, χ x * eZMod x) * star (∑ x : ZMod p, χ x * eZMod x) = (p : ℂ) := by
  have h1 : χ 1 = 1 := by
    have h := hmul 1 1; rw [mul_one] at h
    have hne : χ 1 ≠ 0 := fun hz => by
      have hs := hstar 1 one_ne_zero; rw [hz, zero_mul] at hs; exact zero_ne_one hs
    exact (mul_left_cancel₀ hne (by rw [← h, mul_one])).symm
  have hstar_e : ∀ y : ZMod p, star (eZMod y) = eZMod (-y) := fun y => by
    unfold eZMod eMod
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * ((y.val : ℤ) : ℂ) / (p : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((-(y.val : ℤ) : ℤ) : ℂ) / (p : ℂ) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_intCast]
      push_cast; ring
    rw [hconj]
    exact eMod_zmod (-y) (-(y.val : ℤ)) (by push_cast; simp)
  rw [star_sum, Finset.sum_mul]
  have hexp :
      ∑ x : ZMod p, χ x * eZMod x * ∑ y : ZMod p, star (χ y * eZMod y) =
      ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ t : ZMod p, χ t * eZMod (y * (t - 1)) := by
    calc ∑ x : ZMod p, χ x * eZMod x * ∑ y : ZMod p, star (χ y * eZMod y)
        = ∑ y : ZMod p, ∑ x : ZMod p, (χ x * star (χ y)) * eZMod (x - y) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            rw [star_mul', hstar_e, sub_eq_add_neg, eZMod_add]; ring
      _ = ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ x : ZMod p, (χ x * star (χ y)) * eZMod (x - y) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
            simp [h0]
      _ = ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ t : ZMod p, χ t * eZMod (y * (t - 1)) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
            refine (Fintype.sum_equiv (Equiv.mulRight₀ y hy0) _ _ fun t => ?_).symm
            simp only [Equiv.mulRight₀_apply, hmul, mul_assoc, hstar y hy0, mul_one]
            congr 2; ring
  rw [hexp, Finset.sum_comm]
  have hinner : ∀ t : ZMod p,
      ∑ y ∈ Finset.univ.erase (0 : ZMod p), χ t * eZMod (y * (t - 1)) =
      χ t * ((if (t - 1) = 0 then (p : ℂ) else 0) - 1) := by
    intro t
    rw [← Finset.mul_sum]; congr 1
    have hfull := sum_eZMod_eq (t - 1)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hfull
    simp only [mul_zero, eZMod_zero] at hfull
    have hcomm : ∑ y ∈ Finset.univ.erase (0 : ZMod p), eZMod (y * (t - 1)) =
        ∑ y ∈ Finset.univ.erase (0 : ZMod p), eZMod ((t - 1) * y) :=
      Finset.sum_congr rfl fun y _ => by rw [mul_comm]
    rw [hcomm]; linear_combination hfull
  simp_rw [hinner, mul_sub, mul_one, Finset.sum_sub_distrib, hsum, sub_zero]
  rw [Finset.sum_eq_single (1 : ZMod p)]
  · simp [h1]
  · intro t _ ht
    have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

end CongruentNumbers
