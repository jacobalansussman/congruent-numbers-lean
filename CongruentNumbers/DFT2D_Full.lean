import CongruentNumbers.DFT2D

/-!
# Phase 2C — Full 2D Finite DFT of `χ_n` mod `4m`

Proves:
1. `gaussSum2D_squarefree_odd`: 2D quadratic Gauss sum for every odd squarefree `m`.
2. `dft2D_chiN_even`: exact 2D DFT of `χ_{2m}` mod `4m` with `rootSign (2 * m)`.
3. `dft2D_chiN_odd`: exact 2D DFT of `χ_m` mod `4m` with `rootSign m`.
-/

namespace CongruentNumbers

open Complex Real

/-- 2D CRT factorization for range sums over `Finset.range (m₁ * m₂)`. -/
lemma sum2D_range_mul_crt {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (f : ℤ → ℤ → ℂ) (hf : ∀ x₁ y₁ x₂ y₂, (m₁ : ℤ) ∣ x₁ - x₂ → (m₁ : ℤ) ∣ y₁ - y₂ → f x₁ y₁ = f x₂ y₂)
    (g : ℤ → ℤ → ℂ) (hg : ∀ x₁ y₁ x₂ y₂, (m₂ : ℤ) ∣ x₁ - x₂ → (m₂ : ℤ) ∣ y₁ - y₂ → g x₁ y₁ = g x₂ y₂) :
    ∑ a ∈ Finset.range (m₁ * m₂), ∑ b ∈ Finset.range (m₁ * m₂), f a b * g a b =
      (∑ a₁ ∈ Finset.range m₁, ∑ b₁ ∈ Finset.range m₁, f ((m₂ : ℤ) * a₁) ((m₂ : ℤ) * b₁)) *
      (∑ a₂ ∈ Finset.range m₂, ∑ b₂ ∈ Finset.range m₂, g ((m₁ : ℤ) * a₂) ((m₁ : ℤ) * b₂)) := by
  have hinner : ∀ a : ℕ,
      ∑ b ∈ Finset.range (m₁ * m₂), f a b * g a b =
        (∑ b₁ ∈ Finset.range m₁, f a ((m₂ : ℤ) * b₁)) *
        (∑ b₂ ∈ Finset.range m₂, g a ((m₁ : ℤ) * b₂)) := fun a =>
    sum_range_mul_crt hcop (fun b => f a b) (fun x y h => hf a x a y (by simp) h)
      (fun b => g a b) (fun x y h => hg a x a y (by simp) h)
  simp_rw [hinner]
  exact sum_range_mul_crt hcop
    (fun a => ∑ b₁ ∈ Finset.range m₁, f a ((m₂ : ℤ) * b₁))
    (fun x y h => Finset.sum_congr rfl fun b₁ _ => hf x _ y _ h (by simp))
    (fun a => ∑ b₂ ∈ Finset.range m₂, g a ((m₁ : ℤ) * b₂))
    (fun x y h => Finset.sum_congr rfl fun b₂ _ => hg x _ y _ h (by simp))

lemma jacobiSym_modEq_left {a b : ℤ} {m : ℕ} (h : (m : ℤ) ∣ a - b) :
    jacobiSym a m = jacobiSym b m := by
  obtain ⟨k, hk⟩ := h
  have ha : a = b + (m : ℤ) * k := by linarith
  rw [ha, jacobiSym.mod_left (b + (m : ℤ) * k), Int.add_mul_emod_self_left, ← jacobiSym.mod_left b]

private lemma sum_range_eq_sum_zmod {p : ℕ} [NeZero p] (F : ZMod p → ℂ) :
    ∑ a ∈ Finset.range p, F (a : ZMod p) = ∑ a : ZMod p, F a := by
  refine Finset.sum_bij (fun a _ => (a : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a₁ ha₁ a₂ ha₂ h
    rw [Finset.mem_range] at ha₁ ha₂
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha₁, ZMod.val_natCast_of_lt ha₂] at h1
    exact h1
  · intro b _
    exact ⟨b.val, Finset.mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩

private lemma jacobiSym_eq_legendreSym {p : ℕ} [Fact p.Prime] (a : ℤ) :
    jacobiSym a p = legendreSym p a := by
  have hp : p.Prime := Fact.out
  simp [jacobiSym, Nat.primeFactorsList_prime hp]

lemma eMod_mul_left_cancel {m₁ m₂ : ℕ} (hm₂ : m₂ ≠ 0) (k : ℤ) :
    eMod (m₁ * m₂) ((m₂ : ℤ) * k) = eMod m₁ k := by
  unfold eMod
  congr 1
  have hm₂' : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂
  push_cast
  field_simp [hm₂']

lemma jacobiSym_sq_mul_left_of_coprime {c x : ℤ} {m : ℕ}
    (hcop : IsCoprime c (m : ℤ)) :
    jacobiSym (c ^ 2 * x) m = jacobiSym x m := by
  rw [jacobiSym.mul_left, sq, jacobiSym.mul_left]
  have h1 : jacobiSym c m * jacobiSym c m = 1 := by
    have hc : jacobiSym c m ≠ 0 := by
      intro h0
      have := jacobiSym.eq_zero_iff.mp h0
      have hgcd : Int.gcd c m = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
      exact this.2 hgcd
    rcases jacobiSym.trichotomy c m with h | h | h
    · exact False.elim (hc h)
    · rw [h]; norm_num
    · rw [h]; norm_num
  rw [h1, one_mul]

private lemma isCoprime_natCast_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    IsCoprime (a : ℤ) (b : ℤ) :=
  Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using h)

private lemma eMod_bezout_split {m₁ m₂ : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    {c₁ c₂ : ℤ} (hbez : (m₂ : ℤ) * c₁ + (m₁ : ℤ) * c₂ = 1) (k : ℤ) :
    eMod (m₁ * m₂) k = eMod m₁ (c₁ * k) * eMod m₂ (c₂ * k) := by
  have hk : k = (m₂ : ℤ) * (c₁ * k) + (m₁ : ℤ) * (c₂ * k) := by linear_combination k * hbez.symm
  conv_lhs => rw [hk]
  rw [eMod_add, eMod_mul_left_cancel hm₂]
  have hcomm : m₁ * m₂ = m₂ * m₁ := mul_comm m₁ m₂
  rw [hcomm, eMod_mul_left_cancel hm₁]

/-- **2D Quadratic Gauss Sum for every odd squarefree `m`:**
`∑ a, b ∈ range m, J(a² + b² | m) · e((au + bv) / m) = m · J(u² + v² | m)`. -/
theorem gaussSum2D_squarefree_odd :
    ∀ m : ℕ, Odd m → Squarefree m → ∀ u v : ℤ,
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        (jacobiSym ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) m : ℂ) * eMod m ((a : ℤ) * u + (b : ℤ) * v) =
      (m : ℂ) * (jacobiSym (u ^ 2 + v ^ 2) m : ℂ) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm_odd hm_sq u v
    by_cases hm1 : m = 1
    · subst hm1; simp [eMod_zero, jacobiSym]
    have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm_odd
    let p := m.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hm1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    let m' := m / p
    have hm_eq : m = p * m' := (Nat.mul_div_cancel' hp_dvd).symm
    have hp_ne2 : p ≠ 2 := by
      intro h2; have h2dvd : 2 ∣ m := h2 ▸ hp_dvd; obtain ⟨k, hk⟩ := hm_odd; omega
    have hm'_odd : Odd m' := by
      rcases Nat.even_or_odd m' with ⟨k, hk⟩ | hodd
      · exfalso; have h2dvd : 2 ∣ m := ⟨p * k, by rw [hm_eq, hk]; ring⟩; obtain ⟨j, hj⟩ := hm_odd; omega
      · exact hodd
    have hm'_sq : Squarefree m' := hm_sq.squarefree_of_dvd ⟨p, by rw [hm_eq, mul_comm]⟩
    have hcop : Nat.Coprime p m' := by
      refine hp_prime.coprime_iff_not_dvd.mpr fun hpm' => ?_
      have hsq : p * p ∣ m := by obtain ⟨k, hk⟩ := hpm'; exact ⟨k, by rw [hm_eq, hk]; ring⟩
      exact hp_prime.not_isUnit (hm_sq p hsq)
    have hm'_lt : m' < m := Nat.div_lt_self (by omega) hp_prime.one_lt
    have hm'_ne0 : m' ≠ 0 := fun h0 => hm0 (by rw [hm_eq, h0, mul_zero])
    have : Fact p.Prime := ⟨hp_prime⟩
    have : NeZero m' := ⟨hm'_ne0⟩
    obtain ⟨c₁, c₂, hbez_eq⟩ : ∃ c₁ c₂ : ℤ, (m' : ℤ) * c₁ + (p : ℤ) * c₂ = 1 := by
      obtain ⟨c₁, c₂, hc⟩ := isCoprime_natCast_of_coprime hcop.symm
      exact ⟨c₁, c₂, by linarith⟩
    rw [hm_eq]
    have hrew :
        ∑ a ∈ Finset.range (p * m'), ∑ b ∈ Finset.range (p * m'),
          (jacobiSym ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) (p * m') : ℂ) * eMod (p * m') ((a : ℤ) * u + (b : ℤ) * v) =
        ∑ a ∈ Finset.range (p * m'), ∑ b ∈ Finset.range (p * m'),
          ((jacobiSym ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) p : ℂ) * eMod p (c₁ * ((a : ℤ) * u + (b : ℤ) * v))) *
          ((jacobiSym ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) m' : ℂ) * eMod m' (c₂ * ((a : ℤ) * u + (b : ℤ) * v))) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [jacobiSym.mul_right, Int.cast_mul, eMod_bezout_split hp_prime.ne_zero hm'_ne0 hbez_eq]; ring
    rw [hrew, sum2D_range_mul_crt hcop
      (fun a b => (jacobiSym (a ^ 2 + b ^ 2) p : ℂ) * eMod p (c₁ * (a * u + b * v)))
      (fun x₁ y₁ x₂ y₂ hx hy => by
        congr 1
        · congr 1; refine jacobiSym_modEq_left ?_
          obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
          exact ⟨(x₁ + x₂) * k₁ + (y₁ + y₂) * k₂, by linear_combination (x₁ + x₂) * hk₁ + (y₁ + y₂) * hk₂⟩
        · refine eMod_eq_of_modEq hp_prime.ne_zero ?_
          obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
          exact ⟨c₁ * (k₁ * u + k₂ * v), by linear_combination c₁ * u * hk₁ + c₁ * v * hk₂⟩)
      (fun a b => (jacobiSym (a ^ 2 + b ^ 2) m' : ℂ) * eMod m' (c₂ * (a * u + b * v)))
      (fun x₁ y₁ x₂ y₂ hx hy => by
        congr 1
        · congr 1; refine jacobiSym_modEq_left ?_
          obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
          exact ⟨(x₁ + x₂) * k₁ + (y₁ + y₂) * k₂, by linear_combination (x₁ + x₂) * hk₁ + (y₁ + y₂) * hk₂⟩
        · refine eMod_eq_of_modEq hm'_ne0 ?_
          obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
          exact ⟨c₂ * (k₁ * u + k₂ * v), by linear_combination c₂ * u * hk₁ + c₂ * v * hk₂⟩)]
    have hF1 :
        ∑ a₁ ∈ Finset.range p, ∑ b₁ ∈ Finset.range p,
          (jacobiSym (((m' : ℤ) * a₁) ^ 2 + ((m' : ℤ) * b₁) ^ 2) p : ℂ) *
            eMod p (c₁ * (((m' : ℤ) * a₁) * u + ((m' : ℤ) * b₁) * v)) =
        (p : ℂ) * (jacobiSym (u ^ 2 + v ^ 2) p : ℂ) := by
      have hsimp : ∀ a₁ b₁ : ℕ,
          (jacobiSym (((m' : ℤ) * a₁) ^ 2 + ((m' : ℤ) * b₁) ^ 2) p : ℂ) *
            eMod p (c₁ * (((m' : ℤ) * a₁) * u + ((m' : ℤ) * b₁) * v)) =
          legC p ((a₁ : ZMod p) ^ 2 + (b₁ : ZMod p) ^ 2) *
            eZMod ((a₁ : ZMod p) * (u : ZMod p) + (b₁ : ZMod p) * (v : ZMod p)) := by
        intro a₁ b₁
        have hsq : ((m' : ℤ) * a₁) ^ 2 + ((m' : ℤ) * b₁) ^ 2 = (m' : ℤ) ^ 2 * ((a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2) := by ring
        have hj : jacobiSym (((m' : ℤ) * a₁) ^ 2 + ((m' : ℤ) * b₁) ^ 2) p =
            legendreSym p ((a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2) := by
          rw [hsq, jacobiSym_sq_mul_left_of_coprime (isCoprime_natCast_of_coprime hcop.symm),
            jacobiSym_eq_legendreSym]
        have he : eMod p (c₁ * (((m' : ℤ) * a₁) * u + ((m' : ℤ) * b₁) * v)) =
            eZMod ((a₁ : ZMod p) * (u : ZMod p) + (b₁ : ZMod p) * (v : ZMod p)) := by
          unfold eZMod
          refine eMod_zmod _ _ ?_
          have hm'c1 : ((m' : ZMod p) * (c₁ : ZMod p)) = 1 := by
            have := congrArg (Int.cast : ℤ → ZMod p) hbez_eq
            simpa using this
          push_cast
          linear_combination ((a₁ : ZMod p) * (u : ZMod p) + (b₁ : ZMod p) * (v : ZMod p)) * hm'c1
        rw [hj, ← legC_intCast, he]; push_cast; rfl
      simp_rw [hsimp]
      rw [sum_range_eq_sum_zmod (fun a : ZMod p => ∑ b₁ ∈ Finset.range p,
        legC p (a ^ 2 + (b₁ : ZMod p) ^ 2) * eZMod (a * (u : ZMod p) + (b₁ : ZMod p) * (v : ZMod p)))]
      have hinner_zmod : ∀ a : ZMod p,
          ∑ b₁ ∈ Finset.range p, legC p (a ^ 2 + (b₁ : ZMod p) ^ 2) * eZMod (a * (u : ZMod p) + (b₁ : ZMod p) * (v : ZMod p)) =
          ∑ b : ZMod p, legC p (a ^ 2 + b ^ 2) * eZMod (a * (u : ZMod p) + b * (v : ZMod p)) :=
        fun a => sum_range_eq_sum_zmod (fun b : ZMod p => legC p (a ^ 2 + b ^ 2) * eZMod (a * (u : ZMod p) + b * (v : ZMod p)))
      simp_rw [hinner_zmod]
      rw [gaussSum2D_prime hp_ne2 (u : ZMod p) (v : ZMod p)]
      have hcast : legC p ((u : ZMod p) ^ 2 + (v : ZMod p) ^ 2) = (jacobiSym (u ^ 2 + v ^ 2) p : ℂ) := by
        rw [jacobiSym_eq_legendreSym, ← legC_intCast]; push_cast; rfl
      rw [hcast]
    have hF2 :
        ∑ a₂ ∈ Finset.range m', ∑ b₂ ∈ Finset.range m',
          (jacobiSym (((p : ℤ) * a₂) ^ 2 + ((p : ℤ) * b₂) ^ 2) m' : ℂ) *
            eMod m' (c₂ * (((p : ℤ) * a₂) * u + ((p : ℤ) * b₂) * v)) =
        (m' : ℂ) * (jacobiSym (u ^ 2 + v ^ 2) m' : ℂ) := by
      have hsimp : ∀ a₂ b₂ : ℕ,
          (jacobiSym (((p : ℤ) * a₂) ^ 2 + ((p : ℤ) * b₂) ^ 2) m' : ℂ) *
            eMod m' (c₂ * (((p : ℤ) * a₂) * u + ((p : ℤ) * b₂) * v)) =
          (jacobiSym ((a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2) m' : ℂ) * eMod m' ((a₂ : ℤ) * u + (b₂ : ℤ) * v) := by
        intro a₂ b₂
        have hsq : ((p : ℤ) * a₂) ^ 2 + ((p : ℤ) * b₂) ^ 2 = (p : ℤ) ^ 2 * ((a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2) := by ring
        rw [hsq, jacobiSym_sq_mul_left_of_coprime (isCoprime_natCast_of_coprime hcop)]
        congr 1
        refine eMod_eq_of_modEq hm'_ne0 ?_
        exact ⟨-c₁ * ((a₂ : ℤ) * u + (b₂ : ℤ) * v), by linear_combination ((a₂ : ℤ) * u + (b₂ : ℤ) * v) * hbez_eq⟩
      simp_rw [hsimp]
      exact ih m' hm'_lt hm'_odd hm'_sq u v
    rw [hF1, hF2, jacobiSym.mul_right]; push_cast; ring

private lemma dft2D_factor2 {m : ℕ} (hm_odd : Odd m) (hm_sq : Squarefree m)
    {c₁ c₂ : ℤ} (hbez_eq : (m : ℤ) * c₁ + ((4 : ℕ) : ℤ) * c₂ = 1) (u v : ℤ) :
    ∑ a₂ ∈ Finset.range m, ∑ b₂ ∈ Finset.range m,
      (jacobiSym ((((4 : ℕ) : ℤ) * (a₂ : ℤ)) ^ 2 + (((4 : ℕ) : ℤ) * (b₂ : ℤ)) ^ 2) m : ℂ) *
        eMod m (c₂ * ((((4 : ℕ) : ℤ) * (a₂ : ℤ)) * u + (((4 : ℕ) : ℤ) * (b₂ : ℤ)) * v)) =
    (m : ℂ) * (jacobiSym (u ^ 2 + v ^ 2) m : ℂ) := by
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm_odd
  have hcop : Nat.Coprime 4 m := by
    obtain ⟨k, hk⟩ := hm_odd; exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr ⟨k, hk⟩)
  have hsimp : ∀ a₂ b₂ : ℕ,
      (jacobiSym ((((4 : ℕ) : ℤ) * (a₂ : ℤ)) ^ 2 + (((4 : ℕ) : ℤ) * (b₂ : ℤ)) ^ 2) m : ℂ) *
        eMod m (c₂ * ((((4 : ℕ) : ℤ) * (a₂ : ℤ)) * u + (((4 : ℕ) : ℤ) * (b₂ : ℤ)) * v)) =
      (jacobiSym ((a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2) m : ℂ) * eMod m ((a₂ : ℤ) * u + (b₂ : ℤ) * v) := by
    intro a₂ b₂
    have hsq : (((4 : ℕ) : ℤ) * (a₂ : ℤ)) ^ 2 + (((4 : ℕ) : ℤ) * (b₂ : ℤ)) ^ 2 =
        ((4 : ℕ) : ℤ) ^ 2 * ((a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2) := by ring
    rw [hsq, jacobiSym_sq_mul_left_of_coprime (isCoprime_natCast_of_coprime hcop)]
    congr 1
    refine eMod_eq_of_modEq hm0 ?_
    exact ⟨-c₁ * ((a₂ : ℤ) * u + (b₂ : ℤ) * v), by linear_combination ((a₂ : ℤ) * u + (b₂ : ℤ) * v) * hbez_eq⟩
  simp_rw [hsimp]
  exact gaussSum2D_squarefree_odd m hm_odd hm_sq u v

/-- **Full 2D finite DFT for even squarefree `n = 2m` (`m` odd squarefree), period `4m = 2n`.** -/
theorem dft2D_chiN_even {m : ℕ} (hm_odd : Odd m) (hm_sq : Squarefree m) (u v : ℤ) :
    ∑ a ∈ Finset.range (4 * m), ∑ b ∈ Finset.range (4 * m),
      chiN (2 * m) a b * eMod (4 * m) ((a : ℤ) * u + (b : ℤ) * v) =
    4 * Complex.I * (m : ℂ) * rootSign (2 * m) * chiN (2 * m) u v := by
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm_odd
  have hcop : Nat.Coprime 4 m := by
    obtain ⟨k, hk⟩ := hm_odd; exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr ⟨k, hk⟩)
  obtain ⟨c₁, c₂, hbez_eq⟩ : ∃ c₁ c₂ : ℤ, (m : ℤ) * c₁ + ((4 : ℕ) : ℤ) * c₂ = 1 := by
    obtain ⟨c₁, c₂, hc⟩ := isCoprime_natCast_of_coprime hcop.symm; exact ⟨c₁, c₂, by linarith⟩
  have hchi : ∀ a b : ℤ, chiN (2 * m) a b = chi2Even a b * (jacobiSym (a ^ 2 + b ^ 2) m : ℂ) := by
    intro a b; unfold chiN
    rw [ite_eq_right_iff.mpr (by intro h; omega), Nat.mul_div_cancel_left m (by norm_num)]
  simp_rw [hchi, eMod_bezout_split (by norm_num) hm0 hbez_eq]
  have hrew :
      ∑ a ∈ Finset.range (4 * m), ∑ b ∈ Finset.range (4 * m),
        chi2Even a b * (jacobiSym ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) m : ℂ) *
          (eMod 4 (c₁ * ((a : ℤ) * u + (b : ℤ) * v)) * eMod m (c₂ * ((a : ℤ) * u + (b : ℤ) * v))) =
      ∑ a ∈ Finset.range (4 * m), ∑ b ∈ Finset.range (4 * m),
        (chi2Even a b * eMod 4 (c₁ * ((a : ℤ) * u + (b : ℤ) * v))) *
        ((jacobiSym ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) m : ℂ) * eMod m (c₂ * ((a : ℤ) * u + (b : ℤ) * v))) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hrew, sum2D_range_mul_crt hcop
    (fun a b => chi2Even a b * eMod 4 (c₁ * (a * u + b * v)))
    (fun x₁ y₁ x₂ y₂ hx hy => by
      congr 1
      · rw [← chi2Even_periodic x₁ y₁, ← chi2Even_periodic x₂ y₂]
        obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
        have h1 : x₁ % 4 = x₂ % 4 := by omega
        have h2 : y₁ % 4 = y₂ % 4 := by omega
        rw [h1, h2]
      · refine eMod_eq_of_modEq (by norm_num) ?_
        obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
        exact ⟨c₁ * (k₁ * u + k₂ * v), by linear_combination c₁ * u * hk₁ + c₁ * v * hk₂⟩)
    (fun a b => (jacobiSym (a ^ 2 + b ^ 2) m : ℂ) * eMod m (c₂ * (a * u + b * v)))
    (fun x₁ y₁ x₂ y₂ hx hy => by
      congr 1
      · congr 1; refine jacobiSym_modEq_left ?_
        obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
        exact ⟨(x₁ + x₂) * k₁ + (y₁ + y₂) * k₂, by linear_combination (x₁ + x₂) * hk₁ + (y₁ + y₂) * hk₂⟩
      · refine eMod_eq_of_modEq hm0 ?_
        obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
        exact ⟨c₂ * (k₁ * u + k₂ * v), by linear_combination c₂ * u * hk₁ + c₂ * v * hk₂⟩)]
  have hm_mod2 : (m : ℤ) % 2 = 1 := by obtain ⟨k, hk⟩ := hm_odd; omega
  have hF1 :
      ∑ a₁ ∈ Finset.range 4, ∑ b₁ ∈ Finset.range 4,
        chi2Even ((m : ℤ) * a₁) ((m : ℤ) * b₁) * eMod 4 (c₁ * (((m : ℤ) * a₁) * u + ((m : ℤ) * b₁) * v)) =
      (if (m : ℤ) % 4 = 1 then (1 : ℂ) else -1) * (4 * Complex.I * chi2Even u v) := by
    have hsimp : ∀ a₁ b₁ : ℕ,
        chi2Even ((m : ℤ) * a₁) ((m : ℤ) * b₁) * eMod 4 (c₁ * (((m : ℤ) * a₁) * u + ((m : ℤ) * b₁) * v)) =
        (if (m : ℤ) % 4 = 1 then (1 : ℂ) else -1) * (chi2Even a₁ b₁ * eMod 4 ((a₁ : ℤ) * u + (b₁ : ℤ) * v)) := by
      intro a₁ b₁
      rw [chi2Even_mul_odd hm_mod2, mul_assoc]
      congr 2
      refine eMod_eq_of_modEq (by norm_num) ?_
      exact ⟨-c₂ * ((a₁ : ℤ) * u + (b₁ : ℤ) * v), by linear_combination ((a₁ : ℤ) * u + (b₁ : ℤ) * v) * hbez_eq⟩
    simp_rw [hsimp, ← Finset.mul_sum]; rw [dft2D_chi2Even]
  have hroot : (if (m : ℤ) % 4 = 1 then (1 : ℂ) else -1) = rootSign (2 * m) := by
    unfold rootSign
    have hm4 : (m : ℤ) % 4 = ((m % 4 : ℕ) : ℤ) := by omega
    rw [hm4]
    obtain ⟨k, hk⟩ := hm_odd
    have hcases : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases hcases with h | h
    · rw [h]; norm_num; omega
    · rw [h]; norm_num; omega
  rw [hF1, dft2D_factor2 hm_odd hm_sq hbez_eq, hroot]; ring

/-- **Full 2D finite DFT for odd squarefree `m`, period `4m`.** -/
theorem dft2D_chiN_odd {m : ℕ} (hm_odd : Odd m) (hm_sq : Squarefree m) (u v : ℤ) :
    ∑ a ∈ Finset.range (4 * m), ∑ b ∈ Finset.range (4 * m),
      chiN m a b * eMod (4 * m) ((a : ℤ) * u + (b : ℤ) * v) =
    if (u + v) % 2 = 0 then
      4 * (m : ℂ) * (1 + Complex.I) * rootSign m * chiN m ((u + v) / 2) ((v - u) / 2)
    else 0 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm_odd
  have hcop : Nat.Coprime 4 m := by
    obtain ⟨k, hk⟩ := hm_odd; exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr ⟨k, hk⟩)
  obtain ⟨c₁, c₂, hbez_eq⟩ : ∃ c₁ c₂ : ℤ, (m : ℤ) * c₁ + ((4 : ℕ) : ℤ) * c₂ = 1 := by
    obtain ⟨c₁, c₂, hc⟩ := isCoprime_natCast_of_coprime hcop.symm; exact ⟨c₁, c₂, by linarith⟩
  have hm_mod2n : m % 2 = 1 := Nat.odd_iff.mp hm_odd
  have hchi : ∀ a b : ℤ, chiN m a b = chi2Odd a b * (jacobiSym (a ^ 2 + b ^ 2) m : ℂ) := by
    intro a b; unfold chiN; rw [ite_eq_left_iff.mpr (fun h => False.elim (h hm_mod2n))]
  simp_rw [hchi, eMod_bezout_split (by norm_num) hm0 hbez_eq]
  have hrew :
      ∑ a ∈ Finset.range (4 * m), ∑ b ∈ Finset.range (4 * m),
        chi2Odd a b * (jacobiSym ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) m : ℂ) *
          (eMod 4 (c₁ * ((a : ℤ) * u + (b : ℤ) * v)) * eMod m (c₂ * ((a : ℤ) * u + (b : ℤ) * v))) =
      ∑ a ∈ Finset.range (4 * m), ∑ b ∈ Finset.range (4 * m),
        (chi2Odd a b * eMod 4 (c₁ * ((a : ℤ) * u + (b : ℤ) * v))) *
        ((jacobiSym ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) m : ℂ) * eMod m (c₂ * ((a : ℤ) * u + (b : ℤ) * v))) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hrew, sum2D_range_mul_crt hcop
    (fun a b => chi2Odd a b * eMod 4 (c₁ * (a * u + b * v)))
    (fun x₁ y₁ x₂ y₂ hx hy => by
      congr 1
      · rw [← chi2Odd_periodic x₁ y₁, ← chi2Odd_periodic x₂ y₂]
        obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
        have h1 : x₁ % 4 = x₂ % 4 := by omega
        have h2 : y₁ % 4 = y₂ % 4 := by omega
        rw [h1, h2]
      · refine eMod_eq_of_modEq (by norm_num) ?_
        obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
        exact ⟨c₁ * (k₁ * u + k₂ * v), by linear_combination c₁ * u * hk₁ + c₁ * v * hk₂⟩)
    (fun a b => (jacobiSym (a ^ 2 + b ^ 2) m : ℂ) * eMod m (c₂ * (a * u + b * v)))
    (fun x₁ y₁ x₂ y₂ hx hy => by
      congr 1
      · congr 1; refine jacobiSym_modEq_left ?_
        obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
        exact ⟨(x₁ + x₂) * k₁ + (y₁ + y₂) * k₂, by linear_combination (x₁ + x₂) * hk₁ + (y₁ + y₂) * hk₂⟩
      · refine eMod_eq_of_modEq hm0 ?_
        obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
        exact ⟨c₂ * (k₁ * u + k₂ * v), by linear_combination c₂ * u * hk₁ + c₂ * v * hk₂⟩)]
  have hm_mod2 : (m : ℤ) % 2 = 1 := by omega
  have hF1 :
      ∑ a₁ ∈ Finset.range 4, ∑ b₁ ∈ Finset.range 4,
        chi2Odd ((m : ℤ) * a₁) ((m : ℤ) * b₁) * eMod 4 (c₁ * (((m : ℤ) * a₁) * u + ((m : ℤ) * b₁) * v)) =
      (if (m : ℤ) % 4 = 1 then (1 : ℂ) else -1) *
        (if (u + v) % 2 = 0 then 4 * (1 + Complex.I) * chi2Odd ((u + v) / 2) ((v - u) / 2) else 0) := by
    have hsimp : ∀ a₁ b₁ : ℕ,
        chi2Odd ((m : ℤ) * a₁) ((m : ℤ) * b₁) * eMod 4 (c₁ * (((m : ℤ) * a₁) * u + ((m : ℤ) * b₁) * v)) =
        (if (m : ℤ) % 4 = 1 then (1 : ℂ) else -1) * (chi2Odd a₁ b₁ * eMod 4 ((a₁ : ℤ) * u + (b₁ : ℤ) * v)) := by
      intro a₁ b₁
      rw [chi2Odd_mul_odd hm_mod2, mul_assoc]
      congr 2
      refine eMod_eq_of_modEq (by norm_num) ?_
      exact ⟨-c₂ * ((a₁ : ℤ) * u + (b₁ : ℤ) * v), by linear_combination ((a₁ : ℤ) * u + (b₁ : ℤ) * v) * hbez_eq⟩
    simp_rw [hsimp, ← Finset.mul_sum]; rw [dft2D_chi2Odd]
  rw [hF1, dft2D_factor2 hm_odd hm_sq hbez_eq]
  by_cases hev : (u + v) % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hev)), ite_eq_left_iff.mpr (fun h => False.elim (h hev))]
    have huv : u ^ 2 + v ^ 2 = 2 * (((u + v) / 2) ^ 2 + ((v - u) / 2) ^ 2) := by
      set a := (u + v) / 2; set b := (v - u) / 2
      have h1 : 2 * a = u + v := by omega
      have h2 : 2 * b = v - u := by omega
      have hsq : 4 * (a ^ 2 + b ^ 2) = 2 * (u ^ 2 + v ^ 2) := by
        linear_combination (2 * a + u + v) * h1 + (2 * b + v - u) * h2
      linarith
    rw [huv, jacobiSym.mul_left, Int.cast_mul]
    have hroot : (if (m : ℤ) % 4 = 1 then (1 : ℂ) else -1) * (jacobiSym 2 m : ℂ) = rootSign m := by
      have h2 := jacobiSym.at_two hm_odd
      unfold rootSign
      have hm4 : (m : ℤ) % 4 = ((m % 4 : ℕ) : ℤ) := by omega
      rw [hm4]
      have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
      rcases hm8 with h | h | h | h <;>
        · have hχ8 : ZMod.χ₈ (m : ZMod 8) = if m % 8 = 1 ∨ m % 8 = 7 then 1 else -1 := by
            have hcast : (m : ZMod 8) = ((m % 8 : ℕ) : ZMod 8) := by
              conv_lhs => rw [← Nat.mod_add_div m 8]
              push_cast
              simp [show (8 : ZMod 8) = 0 by decide]
            rw [hcast, h]; decide
          have hm4v : m % 4 = (m % 8) % 4 := by omega
          rw [h2, hχ8, hm4v, h]; norm_num
    calc (if (m : ℤ) % 4 = 1 then (1 : ℂ) else -1) *
            (4 * (1 + Complex.I) * chi2Odd ((u + v) / 2) ((v - u) / 2)) *
            ((m : ℂ) * ((jacobiSym 2 m : ℂ) * (jacobiSym (((u + v) / 2) ^ 2 + ((v - u) / 2) ^ 2) m : ℂ)))
        = 4 * (m : ℂ) * (1 + Complex.I) *
            ((if (m : ℤ) % 4 = 1 then (1 : ℂ) else -1) * (jacobiSym 2 m : ℂ)) *
            (chi2Odd ((u + v) / 2) ((v - u) / 2) *
              (jacobiSym (((u + v) / 2) ^ 2 + ((v - u) / 2) ^ 2) m : ℂ)) := by ring
      _ = _ := by rw [hroot]
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hev h)),
        ite_eq_right_iff.mpr (fun h => False.elim (hev h))]
    ring

end CongruentNumbers
