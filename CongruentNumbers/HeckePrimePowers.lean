import CongruentNumbers.HeckeDirichlet

/-!
# Phase 2G (Part 2) — Exact Prime-Power Evaluations of `heckeCoeff`

Proves the exact prime-power formulas matching the local Euler factors of `E_n : y² = x³ - n² x`:
1. `heckeCoeff_prime_pow_dvd`: for `0 < n` and `p ∣ 2 * n`, `heckeCoeff n (p ^ (e + 1)) = 0`.
2. `heckeCoeff_prime_pow_three_mod_four`: for `p ≡ 3 (mod 4)`, `p ∤ n`:
   `heckeCoeff n (p ^ (2 * r)) = (-p)^r` and `heckeCoeff n (p ^ (2 * r + 1)) = 0`.
3. `heckeCoeff_prime_pow_one_mod_four`: for `p ≡ 1 (mod 4)`, `IsPrimary ϖ`, `gNorm ϖ = p`:
   `heckeCoeff n (p ^ e) = ∑ j ∈ Finset.range (e + 1), psiN n ϖ ^ j * psiN n (star ϖ) ^ (e - j)`.
4. `chiN_primary_one_mod_four`: `chiN n ϖ.re ϖ.im = legC p (n : ZMod p)` for squarefree `n > 0`.
-/

namespace CongruentNumbers

open Complex Real

/-- For every prime `p ∣ 2 * n` (with `0 < n`) and `e ≥ 1`, `heckeCoeff n (p ^ e) = 0`. -/
theorem heckeCoeff_prime_pow_dvd {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpd : p ∣ 2 * n)
    (e : ℕ) (he : 1 ≤ e) : heckeCoeff n (p ^ e) = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    exact heckeCoeff_eq_zero_of_even n (dvd_pow_self 2 (by omega))
  · have hpn : p ∣ n := (hp.dvd_mul.mp hpd).resolve_left fun h2 =>
      hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2) hp.two_le)
    unfold heckeCoeff
    have hsum : ∑ z ∈ gNormSet (p ^ e), psiN n z = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [mem_gNormSet] at hz
      have hsq : z.re ^ 2 + z.im ^ 2 = ((p ^ e : ℕ) : ℤ) := by rw [← gNorm_intCast, hz]
      have hjac0 : ∀ m : ℕ, m ≠ 0 → p ∣ m → jacobiSym (z.re ^ 2 + z.im ^ 2) m = 0 := fun m hm hpm => by
        rw [jacobiSym.eq_zero_iff]
        refine ⟨hm, fun hgcd => ?_⟩
        have hp_dvd : p ∣ (z.re ^ 2 + z.im ^ 2).gcd m := by
          rw [hsq]; simp only [Int.gcd, Int.natAbs_natCast]
          exact Nat.dvd_gcd (dvd_pow_self p (by omega)) hpm
        rw [hgcd] at hp_dvd
        exact hp.not_dvd_one hp_dvd
      unfold psiN chiN
      split_ifs with hodd
      · unfold chi2Odd; rw [hjac0 n (by omega) hpn]; simp
      · unfold chi2Even
        have h2n : 2 ∣ n := by omega
        have hm_ne0 : n / 2 ≠ 0 := by omega
        have hpm : p ∣ n / 2 := by
          have hmul : 2 * (n / 2) = n := Nat.mul_div_cancel' h2n
          rw [← hmul] at hpn
          exact (hp.dvd_mul.mp hpn).resolve_left fun h2 =>
            hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2) hp.two_le)
        rw [hjac0 (n / 2) hm_ne0 hpm]; simp
    rw [hsum, mul_zero]

/-- If `p ≡ 3 (mod 4)` is prime and `p ∣ gNorm z`, then `(p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im`. -/
lemma dvd_re_im_of_dvd_gNorm_three_mod_four {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    {z : GaussianInt} (h : p ∣ gNorm z) : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : z.re ^ 2 + z.im ^ 2 = (gNorm z : ℤ) := (gNorm_intCast z).symm
  have hmod : ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) = 0 := by
    obtain ⟨k, hk⟩ := h
    have h1 : ((z.re ^ 2 + z.im ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [hsq, hk]; push_cast; simp
    simpa using h1
  have hre0 : (z.re : ZMod p) = 0 := by
    by_contra hne
    have hinv : ((z.im : ZMod p) * (z.re : ZMod p)⁻¹) ^ 2 = -1 := by
      have h1 : (z.im : ZMod p) ^ 2 = -((z.re : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right hmod
      rw [mul_pow, h1, neg_mul, ← mul_pow, mul_inv_cancel₀ hne, one_pow]
    have hleg : legendreSym p (-1) = 1 := by
      rw [legendreSym.eq_one_iff p (by
        intro h0
        simp only [Int.cast_neg, Int.cast_one] at h0
        exact one_ne_zero (neg_eq_zero.mp h0))]
      exact ⟨(z.im : ZMod p) * (z.re : ZMod p)⁻¹, by push_cast; rw [← sq, hinv]⟩
    have hp2 : p ≠ 2 := by omega
    rw [legendreSym.at_neg_one hp2] at hleg
    have hχ4 : ZMod.χ₄ (p : ZMod 4) = -1 := by
      have hcast : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
        conv_lhs => rw [← Nat.mod_add_div p 4]
        push_cast; simp [show (4 : ZMod 4) = 0 by decide]
      rw [hcast, hp3]; decide
    rw [hχ4] at hleg; norm_num at hleg
  have him0 : (z.im : ZMod p) = 0 := by
    rw [hre0, zero_pow two_ne_zero, zero_add] at hmod
    exact eq_zero_of_pow_eq_zero hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hre0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp him0⟩

/-- Prime-power evaluation for inert primes `p ≡ 3 (mod 4)` with `p ∤ n`. -/
theorem heckeCoeff_prime_pow_three_mod_four {n p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hpn : ¬ (p ∣ n)) (r : ℕ) :
    heckeCoeff n (p ^ (2 * r)) = (-(p : ℂ)) ^ r ∧ heckeCoeff n (p ^ (2 * r + 1)) = 0 := by
  let q : GaussianInt := ⟨-(p : ℤ), 0⟩
  have hqP : IsPrimary q := ⟨by simp [q]; omega, by simp [q], by simp [q]; omega⟩
  have hqN : gNorm q = p * p := by
    apply Nat.cast_injective (R := ℤ); rw [gNorm_intCast]; simp [q]; ring
  have hq_dvd : ∀ z : GaussianInt, p ∣ gNorm z → ∃ w : GaussianInt, z = q * w := fun z hz => by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := dvd_re_im_of_dvd_gNorm_three_mod_four hp hp3 hz
    refine ⟨⟨-a, -b⟩, ?_⟩
    ext <;> simp [q, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hb]
  -- 1. Odd powers have empty gNormSet
  have hodd_empty : ∀ k : ℕ, gNormSet (p ^ (2 * k + 1)) = ∅ := by
    intro k
    induction k with
    | zero =>
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; rw [mem_gNormSet] at hz
      obtain ⟨w, hw⟩ := hq_dvd z (by rw [hz]; exact dvd_pow_self p (by omega))
      have h1 : p * (p * gNorm w) = p * 1 := by
        calc p * (p * gNorm w) = gNorm q * gNorm w := by rw [hqN]; ring
          _ = gNorm z := by rw [← gNorm_mul, ← hw]
          _ = p * 1 := by rw [hz]; ring
      have h2 : p * gNorm w = 1 := Nat.eq_of_mul_eq_mul_left hp.pos h1
      exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right h2)
    | succ k ih =>
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; rw [mem_gNormSet] at hz
      obtain ⟨w, hw⟩ := hq_dvd z (by rw [hz]; exact dvd_pow_self p (by omega))
      have hNw : gNorm w = p ^ (2 * k + 1) := by
        have h1 : (p * p) * gNorm w = (p * p) * p ^ (2 * k + 1) := by
          calc (p * p) * gNorm w = gNorm q * gNorm w := by rw [hqN]
            _ = gNorm z := by rw [← gNorm_mul, ← hw]
            _ = p ^ (2 * (k + 1) + 1) := hz
            _ = (p * p) * p ^ (2 * k + 1) := by
                rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add]; ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) h1
      have hwmem : w ∈ gNormSet (p ^ (2 * k + 1)) := mem_gNormSet.mpr hNw
      rw [ih] at hwmem; exact Finset.notMem_empty w hwmem
  -- 2. Even powers have primarySet = {q ^ r}
  have heven_set : ∀ k : ℕ, primarySet (p ^ (2 * k)) = {q ^ k} := by
    intro k
    induction k with
    | zero =>
      ext z; simp only [mul_zero, pow_zero, mem_primarySet, Finset.mem_singleton, gNorm_eq_one_iff]
      exact ⟨fun ⟨hu, hP⟩ => unit_eq_one_of_isPrimary hu isPrimary_one (by simpa using hP),
        fun h => h ▸ ⟨by decide, isPrimary_one⟩⟩
    | succ k ih =>
      ext z; rw [mem_primarySet, Finset.mem_singleton]
      constructor
      · rintro ⟨hNz, hzP⟩
        obtain ⟨w, hw⟩ := hq_dvd z (by rw [hNz]; exact dvd_pow_self p (by omega))
        have hNw : gNorm w = p ^ (2 * k) := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) (by
          calc (p * p) * gNorm w = gNorm q * gNorm w := by rw [hqN]
            _ = gNorm z := by rw [← gNorm_mul, ← hw]
            _ = p ^ (2 * (k + 1)) := hNz
            _ = (p * p) * p ^ (2 * k) := by
                rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring)
        have hwP : IsPrimary w := isPrimary_of_mul_left hqP (hw ▸ hzP)
        have hwmem : w ∈ primarySet (p ^ (2 * k)) := mem_primarySet.mpr ⟨hNw, hwP⟩
        rw [ih, Finset.mem_singleton] at hwmem
        rw [hw, hwmem, pow_succ']
      · rintro rfl
        have hNq_pow : ∀ j : ℕ, gNorm (q ^ j) = p ^ (2 * j) := fun j => by
          induction j with
          | zero => simp [gNorm]
          | succ j ihj =>
              rw [pow_succ, gNorm_mul, ihj, hqN, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; ring
        have hPq_pow : ∀ j : ℕ, IsPrimary (q ^ j) := fun j => by
          induction j with
          | zero => exact isPrimary_one
          | succ j ihj => rw [pow_succ]; exact isPrimary_mul ihj hqP
        exact ⟨hNq_pow (k + 1), hPq_pow (k + 1)⟩
  -- 3. Evaluate psiN n q = -(p : ℂ)
  have hpsi_q : psiN n q = -(p : ℂ) := by
    have hq_sq : q.re ^ 2 + q.im ^ 2 = (p : ℤ) ^ 2 := by simp [q]
    have hq_u : unitPrimary q.re q.im = 1 := unitPrimary_eq_of_primary hqP.1 hqP.2.1 hqP.2.2
    have hjac1 : ∀ m : ℕ, ¬ (p ∣ m) → jacobiSym ((p : ℤ) ^ 2) m = 1 := fun m hpm => by
      rw [sq, jacobiSym.mul_left]
      have hcop : ((p : ℤ)).gcd m = 1 := by
        simp only [Int.gcd, Int.natAbs_natCast]
        exact hp.coprime_iff_not_dvd.mpr hpm
      rcases jacobiSym.eq_one_or_neg_one hcop with h1 | h1 <;> rw [h1] <;> norm_num
    have hchi_q : chiN n q.re q.im = 1 := by
      unfold chiN
      split_ifs with hodd
      · unfold chi2Odd; rw [hq_u, hq_sq, hjac1 n hpn]; norm_num
      · unfold chi2Even
        have hp_mod8 : ((p : ℤ) ^ 2) % 8 = 1 := by
          have : (p : ℤ) % 8 = 3 ∨ (p : ℤ) % 8 = 7 := by omega
          rcases this with h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)
        have hpm : ¬ (p ∣ n / 2) := fun hd => hpn (dvd_trans hd (Nat.div_dvd_of_dvd (by omega)))
        rw [hq_u, hq_sq, hp_mod8, hjac1 (n / 2) hpm]; norm_num
    unfold psiN; rw [hchi_q, one_mul]; unfold gToC; simp [q]
  have hp_odd : (p ^ (2 * r)) % 2 = 1 := by
    have : p % 2 = 1 := by omega
    rw [Nat.pow_mod, this, one_pow]; norm_num
  constructor
  · rw [heckeCoeff_eq_sum_primary n hp_odd, heven_set r, Finset.sum_singleton]
    have hpow : ∀ k : ℕ, psiN n (q ^ k) = (psiN n q) ^ k := fun k => by
      induction k with
      | zero => exact psiN_unit_eq_one n (Or.inl rfl)
      | succ k ihk => rw [pow_succ, pow_succ, psiN_mul, ihk]
    rw [hpow r, hpsi_q]
  · unfold heckeCoeff; rw [hodd_empty r, Finset.sum_empty, mul_zero]

lemma isPrimary_star {z : GaussianInt} (hz : IsPrimary z) : IsPrimary (star z) := by
  rcases z with ⟨zr, zi⟩
  rcases hz with ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · simpa using h1
  · change (-zi) % 2 = 0; omega
  · change (zr + -zi) % 4 = 1
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h2
    have : zr + -zi = (zr + zi) - 4 * k := by rw [hk]; ring
    rw [this]; omega

/-- Prime-power evaluation for split primes `p ≡ 1 (mod 4)` with primary `ϖ` of norm `p`. -/
theorem heckeCoeff_prime_pow_one_mod_four {n p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    {ϖ : GaussianInt} (hϖP : IsPrimary ϖ) (hϖN : gNorm ϖ = p) (e : ℕ) :
    heckeCoeff n (p ^ e) =
      ∑ j ∈ Finset.range (e + 1), psiN n ϖ ^ j * psiN n (star ϖ) ^ (e - j) := by
  have hϖbarP : IsPrimary (star ϖ) := isPrimary_star hϖP
  have hϖbarN : gNorm (star ϖ) = p := by rw [gNorm_star, hϖN]
  have hϖ_ne_bar : ϖ ≠ star ϖ := by
    intro heq
    have him : ϖ.im = 0 := by
      have := congrArg Zsqrtd.im heq
      have hst : (star ϖ).im = -ϖ.im := by rcases ϖ with ⟨a, b⟩; rfl
      omega
    have hsq : ϖ.re ^ 2 = (p : ℤ) := by
      have := gNorm_intCast ϖ; rw [hϖN, him] at this; linarith
    have hnat : ϖ.re.natAbs * ϖ.re.natAbs = p := by
      apply Nat.cast_injective (R := ℤ); push_cast
      rw [← sq, sq_abs, hsq]
    rcases hp.eq_one_or_self_of_dvd ϖ.re.natAbs ⟨ϖ.re.natAbs, hnat.symm⟩ with h1 | h1
    · rw [h1, mul_one] at hnat; exact hp.ne_one hnat.symm
    · rw [h1] at hnat; have := hp.two_le; nlinarith
  have hϖ_prime : Prime ϖ := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := (gNorm_eq_one_iff ϖ).mpr ((isUnit_gaussianInt_iff ϖ).mp hu)
      rw [hϖN] at this; exact hp.ne_one this
    · have hmul : gNorm a * gNorm b = p := by rw [← gNorm_mul, ← hab, hϖN]
      rcases hp.eq_one_or_self_of_dvd (gNorm a) ⟨gNorm b, hmul.symm⟩ with ha | ha
      · exact Or.inl ((isUnit_gaussianInt_iff a).mpr ((gNorm_eq_one_iff a).mp ha))
      · rw [ha] at hmul
        have hb : gNorm b = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
        exact Or.inr ((isUnit_gaussianInt_iff b).mpr ((gNorm_eq_one_iff b).mp hb))
  have hϖ_not_dvd_bar : ¬ (ϖ ∣ star ϖ) := by
    rintro ⟨u, hu⟩
    have hu1 : gNorm u = 1 := Nat.eq_of_mul_eq_mul_left (hϖN.symm ▸ hp.pos) (by
      rw [← gNorm_mul, ← hu, hϖbarN, hϖN, mul_one])
    have hu_eq : u = 1 := unit_eq_one_of_isPrimary ((gNorm_eq_one_iff u).mp hu1) hϖP
      (by rw [mul_comm, ← hu]; exact hϖbarP)
    exact hϖ_ne_bar (by rw [hu, hu_eq, mul_one])
  have hset : primarySet (p ^ e) = (Finset.range (e + 1)).image (fun j => ϖ ^ j * star ϖ ^ (e - j)) := by
    induction e with
    | zero =>
      ext z
      rw [pow_zero, zero_add, Finset.range_one, Finset.image_singleton, pow_zero, Nat.sub_zero,
        pow_zero, mul_one, Finset.mem_singleton, mem_primarySet, gNorm_eq_one_iff]
      exact ⟨fun ⟨hu, hP⟩ => unit_eq_one_of_isPrimary hu isPrimary_one (by simpa using hP),
        fun h => h ▸ ⟨by decide, isPrimary_one⟩⟩
    | succ e ih =>
      ext z; rw [mem_primarySet, Finset.mem_image]
      constructor
      · rintro ⟨hNz, hzP⟩
        have hϖ_dvd_mul : ϖ ∣ z * star z := by
          rw [mul_star_eq_gNorm, hNz, pow_succ]; push_cast
          exact dvd_mul_of_dvd_right ⟨star ϖ, by rw [mul_star_eq_gNorm, hϖN]⟩ _
        rcases hϖ_prime.dvd_or_dvd hϖ_dvd_mul with ⟨w, hw⟩ | ⟨w, hw⟩
        · have hNw : gNorm w = p ^ e := Nat.eq_of_mul_eq_mul_left hp.pos (by
            calc p * gNorm w = gNorm ϖ * gNorm w := by rw [hϖN]
              _ = gNorm z := by rw [← gNorm_mul, ← hw]
              _ = p * p ^ e := by rw [hNz, pow_succ'])
          have hwmem : w ∈ primarySet (p ^ e) := mem_primarySet.mpr ⟨hNw, isPrimary_of_mul_left hϖP (hw ▸ hzP)⟩
          rw [ih, Finset.mem_image] at hwmem
          obtain ⟨j, hj, rfl⟩ := hwmem
          refine ⟨j + 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), ?_⟩
          rw [hw, show e + 1 - (j + 1) = e - j by omega, pow_succ']; ring
        · have hz_eq : z = star ϖ * star w := by
            have := congrArg star hw; simpa [star_mul'] using this
          have hNw : gNorm (star w) = p ^ e := Nat.eq_of_mul_eq_mul_left hp.pos (by
            calc p * gNorm (star w) = gNorm (star ϖ) * gNorm (star w) := by rw [hϖbarN]
              _ = gNorm z := by rw [← gNorm_mul, ← hz_eq]
              _ = p * p ^ e := by rw [hNz, pow_succ'])
          have hwmem : star w ∈ primarySet (p ^ e) :=
            mem_primarySet.mpr ⟨hNw, isPrimary_of_mul_left hϖbarP (hz_eq ▸ hzP)⟩
          rw [ih, Finset.mem_image] at hwmem
          obtain ⟨j, hj, heqw⟩ := hwmem
          have hjle : j ≤ e := by have := Finset.mem_range.mp hj; omega
          refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
          rw [hz_eq, ← heqw, show e + 1 - j = (e - j) + 1 by omega, pow_succ']; ring
      · rintro ⟨j, hj, rfl⟩
        have hjle : j ≤ e + 1 := by have := Finset.mem_range.mp hj; omega
        have hpowN : ∀ (w : GaussianInt) (m : ℕ), gNorm (w ^ m) = gNorm w ^ m := fun w m => by
          induction m with | zero => simp [gNorm] | succ m ihm => rw [pow_succ, gNorm_mul, ihm, pow_succ]
        have hpowP : ∀ (w : GaussianInt) (m : ℕ), IsPrimary w → IsPrimary (w ^ m) := fun w m hw => by
          induction m with | zero => exact isPrimary_one | succ m ihm => rw [pow_succ]; exact isPrimary_mul ihm hw
        refine ⟨?_, isPrimary_mul (hpowP ϖ j hϖP) (hpowP (star ϖ) (e + 1 - j) hϖbarP)⟩
        rw [gNorm_mul, hpowN, hpowN, hϖN, hϖbarN, ← pow_add, Nat.add_sub_cancel' hjle]
  have hinj : Set.InjOn (fun j => ϖ ^ j * star ϖ ^ (e - j)) (Finset.range (e + 1)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ ≤ e := by have := Finset.mem_range.mp (Finset.mem_coe.mp hj₁); omega
    have h2 : j₂ ≤ e := by have := Finset.mem_range.mp (Finset.mem_coe.mp hj₂); omega
    have hϖ0 : ϖ ≠ 0 := hϖ_prime.ne_zero
    have hbar0 : star ϖ ≠ 0 := fun h0 => by have := congrArg star h0; simp at this; exact hϖ0 this
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this hj₂ hj₁ heq.symm h2 h1 (Ne.symm hne) (by omega)
    dsimp only at heq
    have hcancel : star ϖ ^ (j₂ - j₁) = ϖ ^ (j₂ - j₁) := by
      have hL : ϖ ^ j₁ * star ϖ ^ (e - j₂) * star ϖ ^ (j₂ - j₁) = ϖ ^ j₁ * star ϖ ^ (e - j₁) := by
        rw [mul_assoc, ← pow_add, show e - j₂ + (j₂ - j₁) = e - j₁ by omega]
      have hR : ϖ ^ j₁ * star ϖ ^ (e - j₂) * ϖ ^ (j₂ - j₁) = ϖ ^ j₂ * star ϖ ^ (e - j₂) := by
        calc ϖ ^ j₁ * star ϖ ^ (e - j₂) * ϖ ^ (j₂ - j₁)
            = (ϖ ^ j₁ * ϖ ^ (j₂ - j₁)) * star ϖ ^ (e - j₂) := by ring
          _ = ϖ ^ j₂ * star ϖ ^ (e - j₂) := by rw [← pow_add, show j₁ + (j₂ - j₁) = j₂ by omega]
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j₁ hϖ0) (pow_ne_zero (e - j₂) hbar0))
        (by rw [hL, hR, heq])
    have hdvd : ϖ ∣ star ϖ ^ (j₂ - j₁) := by rw [hcancel]; exact dvd_pow_self ϖ (by omega)
    exact hϖ_not_dvd_bar (hϖ_prime.dvd_of_dvd_pow hdvd)
  have hp_odd : (p ^ e) % 2 = 1 := by
    have : p % 2 = 1 := by omega
    rw [Nat.pow_mod, this, one_pow]; norm_num
  rw [heckeCoeff_eq_sum_primary n hp_odd, hset, Finset.sum_image hinj]
  have hpow : ∀ (w : GaussianInt) (m : ℕ), psiN n (w ^ m) = psiN n w ^ m := fun w m => by
    induction m with
    | zero => exact psiN_unit_eq_one n (Or.inl rfl)
    | succ m ihm => rw [pow_succ, pow_succ, psiN_mul, ihm]
  refine Finset.sum_congr rfl fun j _ => by rw [psiN_mul, hpow, hpow]

/-- For squarefree `n > 0`, prime `p ≡ 1 (mod 4)`, and primary `ϖ` of norm `p`,
`chiN n ϖ.re ϖ.im = legC p n` (via quadratic reciprocity + the second supplementary law). -/
theorem chiN_primary_one_mod_four {n p : ℕ} [Fact p.Prime] (hn : Squarefree n)
    (hp1 : p % 4 = 1) {ϖ : GaussianInt} (hϖP : IsPrimary ϖ) (hϖN : gNorm ϖ = p) :
    chiN n ϖ.re ϖ.im = legC p (n : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hsq : ϖ.re ^ 2 + ϖ.im ^ 2 = (p : ℤ) := by rw [← gNorm_intCast, hϖN]
  have hu : unitPrimary ϖ.re ϖ.im = 1 := unitPrimary_eq_of_primary hϖP.1 hϖP.2.1 hϖP.2.2
  have hleg : ∀ a : ℤ, (jacobiSym a p : ℂ) = legC p (a : ZMod p) := fun a => by
    have h1 : jacobiSym a p = legendreSym p a := by
      simp [jacobiSym, Nat.primeFactorsList_prime hp]
    rw [h1, legC_intCast]
  unfold chiN
  split_ifs with hodd
  · unfold chi2Odd
    rw [hu, one_mul, hsq, jacobiSym.quadratic_reciprocity_one_mod_four hp1 (Nat.odd_iff.mpr hodd)]
    simpa using hleg (n : ℤ)
  · unfold chi2Even
    have h2n : 2 ∣ n := by omega
    have hm_odd : Odd (n / 2) := by
      rw [Nat.odd_iff]
      by_contra hev
      have h4 : 2 * 2 ∣ n := by
        obtain ⟨k, hk⟩ : 2 ∣ n / 2 := by omega
        exact ⟨k, by omega⟩
      have h21 : 2 = 1 := Nat.isUnit_iff.mp (hn 2 h4)
      omega
    have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
    have hchi2 : (if (p : ℤ) % 8 = 1 then (1 : ℂ) else -1) = (jacobiSym 2 p : ℂ) := by
      rw [jacobiSym.at_two hp_odd]
      have hcast : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
        conv_lhs => rw [← Nat.mod_add_div p 8]
        push_cast; simp [show (8 : ZMod 8) = 0 by decide]
      rw [hcast]
      have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
      rcases hp8 with h | h
      · have hI : (p : ℤ) % 8 = 1 := by omega
        rw [hI, h]; simp [show ZMod.χ₈ (1 : ZMod 8) = 1 by decide]
      · have hI : (p : ℤ) % 8 ≠ 1 := by omega
        rw [ite_eq_right_iff.mpr (fun hc => False.elim (hI hc)), h]
        simp [show ZMod.χ₈ (5 : ZMod 8) = -1 by decide]
    rw [hsq, hu, mul_one, hchi2, jacobiSym.quadratic_reciprocity_one_mod_four hp1 hm_odd]
    rw [← Int.cast_mul, ← jacobiSym.mul_left]
    have hmul : (2 : ℤ) * ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast Nat.mul_div_cancel' h2n
    rw [hmul]
    simpa using hleg (n : ℤ)

end CongruentNumbers
