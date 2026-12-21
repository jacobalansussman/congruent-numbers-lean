import CongruentNumbers.GaussSum2D

/-!
# Characters and finite Fourier transforms modulo four

`unitPrimary` selects a primary associate for odd norm and vanishes for even norm.
`chi2Odd` and `chi2Even` are periodic modulo four in each coordinate.
Their finite transforms and `sum_range_mul_crt` feed the full transforms.
`rootSign` specifies the sign to be proved in the theta transformation.
-/

namespace CongruentNumbers

open Complex Real

/-- For odd `a + b`, returns the unique unit `u ∈ {1, -1, I, -I}` such that
`u * (a + b I) ≡ 1 (mod 2 + 2I)`. Returns `0` when `a + b` is even. -/
noncomputable def unitPrimary (a b : ℤ) : ℂ :=
  if a % 2 = 1 ∧ b % 2 = 0 then
    if (a + b) % 4 = 1 then 1 else -1
  else if a % 2 = 0 ∧ b % 2 = 1 then
    if (a - b) % 4 = 1 then Complex.I else -Complex.I
  else 0

/-- Mod-4 character for odd `n`. -/
noncomputable def chi2Odd (a b : ℤ) : ℂ := unitPrimary a b

/-- Mod-4 character for even `n`: twists `unitPrimary` by `(2 / (a² + b²))`. -/
noncomputable def chi2Even (a b : ℤ) : ℂ :=
  (if (a ^ 2 + b ^ 2) % 8 = 1 then (1 : ℂ) else -1) * unitPrimary a b

/-- The finite-part Hecke character `χ_n(a, b)` for squarefree `n`. -/
noncomputable def chiN (n : ℕ) (a b : ℤ) : ℂ :=
  if n % 2 = 1 then
    chi2Odd a b * (jacobiSym (a ^ 2 + b ^ 2) n : ℂ)
  else
    chi2Even a b * (jacobiSym (a ^ 2 + b ^ 2) (n / 2) : ℂ)

/-- Sign in the theta transformation for positive squarefree `n`: `-1` for `n ≡ 5, 6, 7 (mod 8)`, `+1` for `n ≡ 1, 2, 3 (mod 8)`. -/
noncomputable def rootSign (n : ℕ) : ℂ :=
  if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then -1 else 1

lemma unitPrimary_periodic (a b : ℤ) :
    unitPrimary (a % 4) (b % 4) = unitPrimary a b := by
  unfold unitPrimary
  have ha2 : (a % 4) % 2 = a % 2 := by omega
  have hb2 : (b % 4) % 2 = b % 2 := by omega
  have hab : (a % 4 + b % 4) % 4 = (a + b) % 4 := by omega
  have hsub : (a % 4 - b % 4) % 4 = (a - b) % 4 := by omega
  rw [ha2, hb2, hab, hsub]

lemma chi2Odd_periodic (a b : ℤ) : chi2Odd (a % 4) (b % 4) = chi2Odd a b :=
  unitPrimary_periodic a b

lemma chi2Even_periodic (a b : ℤ) : chi2Even (a % 4) (b % 4) = chi2Even a b := by
  unfold chi2Even
  rw [unitPrimary_periodic]
  by_cases hodd : (a % 2 = 1 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1)
  · have hmod8 : ((a % 4) ^ 2 + (b % 4) ^ 2) % 8 = (a ^ 2 + b ^ 2) % 8 := by
      set qa := a / 4; set ra := a % 4; set qb := b / 4; set rb := b % 4
      have ha : a = 4 * qa + ra := by omega
      have hb : b = 4 * qb + rb := by omega
      have hsq : a ^ 2 + b ^ 2 = ra ^ 2 + rb ^ 2 +
          8 * (2 * qa ^ 2 + qa * ra + 2 * qb ^ 2 + qb * rb) := by
        rw [ha, hb]; ring
      rw [hsq]; omega
    rw [hmod8]
  · have hu : unitPrimary a b = 0 := by
      unfold unitPrimary
      rcases not_or.mp hodd with ⟨h1, h2⟩
      rw [ite_eq_right_iff.mpr (fun h => False.elim (h1 h)),
        ite_eq_right_iff.mpr (fun h => False.elim (h2 h))]
    rw [hu, mul_zero, mul_zero]

lemma unitPrimary_neg (a b : ℤ) : unitPrimary (-a) (-b) = -unitPrimary a b := by
  unfold unitPrimary
  have ha2 : (-a) % 2 = a % 2 := by omega
  have hb2 : (-b) % 2 = b % 2 := by omega
  rw [ha2, hb2]
  split_ifs <;> try omega
  all_goals ring

lemma chi2Odd_mul_odd {m : ℤ} (hm : m % 2 = 1) (a b : ℤ) :
    chi2Odd (m * a) (m * b) = (if m % 4 = 1 then (1 : ℂ) else -1) * chi2Odd a b := by
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases hm4 with h1 | h3
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h h1)), one_mul,
      ← chi2Odd_periodic (m * a), ← chi2Odd_periodic a]
    have ha : (m * a) % 4 = a % 4 := by
      rw [Int.mul_emod, h1, one_mul, Int.emod_emod]
    have hb : (m * b) % 4 = b % 4 := by
      rw [Int.mul_emod, h1, one_mul, Int.emod_emod]
    rw [ha, hb]
  · rw [ite_eq_right_iff.mpr (fun h => by omega), neg_one_mul]
    show unitPrimary (m * a) (m * b) = -unitPrimary a b
    rw [← unitPrimary_neg, ← unitPrimary_periodic (m * a), ← unitPrimary_periodic (-a)]
    have ha : (m * a) % 4 = (-a) % 4 := by
      have h1 : (m * a) % 4 = ((m % 4) * (a % 4)) % 4 := Int.mul_emod m a 4
      rw [h1, h3]; omega
    have hb : (m * b) % 4 = (-b) % 4 := by
      have h1 : (m * b) % 4 = ((m % 4) * (b % 4)) % 4 := Int.mul_emod m b 4
      rw [h1, h3]; omega
    rw [ha, hb]

lemma chi2Even_mul_odd {m : ℤ} (hm : m % 2 = 1) (a b : ℤ) :
    chi2Even (m * a) (m * b) = (if m % 4 = 1 then (1 : ℂ) else -1) * chi2Even a b := by
  unfold chi2Even
  have hm2 : (m ^ 2) % 8 = 1 := by
    have : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
    rcases this with h | h | h | h <;>
      · have hsq : m ^ 2 % 8 = ((m % 8) * (m % 8)) % 8 := by rw [sq, Int.mul_emod]
        rw [hsq, h]; norm_num
  have hnorm : ((m * a) ^ 2 + (m * b) ^ 2) % 8 = (a ^ 2 + b ^ 2) % 8 := by
    have h1 : (m * a) ^ 2 + (m * b) ^ 2 = m ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [h1, Int.mul_emod, hm2, one_mul, Int.emod_emod]
  rw [hnorm]
  have hu := chi2Odd_mul_odd hm a b
  unfold chi2Odd at hu
  rw [hu]; ring

/-- Helper: `eMod 4 k` simplifies to `1, I, -1, -I`. -/
lemma eMod_four_val (k : ℤ) :
    eMod 4 k =
      if k % 4 = 0 then 1
      else if k % 4 = 1 then Complex.I
      else if k % 4 = 2 then -1
      else -Complex.I := by
  have heq : eMod 4 k = eMod 4 (k % 4) := by
    apply eMod_eq_of_modEq (by norm_num)
    exact ⟨k / 4, by omega⟩
  rw [heq]
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> rw [h]
  · simp [eMod_zero]
  · simp only [one_ne_zero, ↓reduceIte]
    unfold eMod
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
        ((Real.pi : ℂ) / 2) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  · simp only [show (2 : ℤ) ≠ 0 by norm_num, show (2 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
    unfold eMod
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  · simp only [show (3 : ℤ) ≠ 0 by norm_num, show (3 : ℤ) ≠ 1 by norm_num,
      show (3 : ℤ) ≠ 2 by norm_num, ↓reduceIte]
    unfold eMod
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring

/-- Exact 16-term mod-4 finite DFT of `chi2Even`. -/
lemma dft2D_chi2Even (u v : ℤ) :
    ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
      chi2Even a b * eMod 4 ((a : ℤ) * u + (b : ℤ) * v) =
    4 * Complex.I * chi2Even u v := by
  have hper : ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
        chi2Even a b * eMod 4 ((a : ℤ) * u + (b : ℤ) * v) =
      ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
        chi2Even a b * eMod 4 ((a : ℤ) * (u % 4) + (b : ℤ) * (v % 4)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    apply eMod_eq_of_modEq (by norm_num)
    refine ⟨(a : ℤ) * (u / 4) + (b : ℤ) * (v / 4), ?_⟩
    have hu : u = 4 * (u / 4) + u % 4 := by omega
    have hv : v = 4 * (v / 4) + v % 4 := by omega
    linear_combination (a : ℤ) * hu + (b : ℤ) * hv
  rw [hper, ← chi2Even_periodic u v]
  have hu : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  have hv : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
    · rw [hu, hv]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, chi2Even, unitPrimary, eMod_four_val]
      apply Complex.ext <;> simp <;> ring

/-- Exact 16-term mod-4 finite DFT of `chi2Odd`. -/
lemma dft2D_chi2Odd (u v : ℤ) :
    ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
      chi2Odd a b * eMod 4 ((a : ℤ) * u + (b : ℤ) * v) =
    if (u + v) % 2 = 0 then
      4 * (1 + Complex.I) * chi2Odd ((u + v) / 2) ((v - u) / 2)
    else 0 := by
  have hper : ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
        chi2Odd a b * eMod 4 ((a : ℤ) * u + (b : ℤ) * v) =
      ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
        chi2Odd a b * eMod 4 ((a : ℤ) * (u % 4) + (b : ℤ) * (v % 4)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    apply eMod_eq_of_modEq (by norm_num)
    refine ⟨(a : ℤ) * (u / 4) + (b : ℤ) * (v / 4), ?_⟩
    have hu : u = 4 * (u / 4) + u % 4 := by omega
    have hv : v = 4 * (v / 4) + v % 4 := by omega
    linear_combination (a : ℤ) * hu + (b : ℤ) * hv
  rw [hper]
  have hshift : (u + v) % 2 = 0 →
      chi2Odd ((u + v) / 2) ((v - u) / 2) =
      chi2Odd ((u % 4 + v % 4) / 2) ((v % 4 - u % 4) / 2) := by
    intro hev
    rw [← chi2Odd_periodic ((u + v) / 2), ← chi2Odd_periodic ((u % 4 + v % 4) / 2)]
    have h1 : (u + v) / 2 = (u % 4 + v % 4) / 2 + 2 * (u / 4 + v / 4) := by omega
    have h2 : (v - u) / 2 = (v % 4 - u % 4) / 2 + 2 * (v / 4 - u / 4) := by omega
    rw [h1, h2]
    unfold chi2Odd unitPrimary
    have ha2 : ((u % 4 + v % 4) / 2 + 2 * (u / 4 + v / 4)) % 4 % 2 =
        ((u % 4 + v % 4) / 2) % 4 % 2 := by omega
    have hb2 : ((v % 4 - u % 4) / 2 + 2 * (v / 4 - u / 4)) % 4 % 2 =
        ((v % 4 - u % 4) / 2) % 4 % 2 := by omega
    have hsum : (((u % 4 + v % 4) / 2 + 2 * (u / 4 + v / 4)) % 4 +
        ((v % 4 - u % 4) / 2 + 2 * (v / 4 - u / 4)) % 4) % 4 =
        (((u % 4 + v % 4) / 2) % 4 + ((v % 4 - u % 4) / 2) % 4) % 4 := by omega
    have hsub : (((u % 4 + v % 4) / 2 + 2 * (u / 4 + v / 4)) % 4 -
        ((v % 4 - u % 4) / 2 + 2 * (v / 4 - u / 4)) % 4) % 4 =
        (((u % 4 + v % 4) / 2) % 4 - ((v % 4 - u % 4) / 2) % 4) % 4 := by omega
    rw [ha2, hb2, hsum, hsub]
  have hev_iff : (u + v) % 2 = 0 ↔ (u % 4 + v % 4) % 2 = 0 := by omega
  by_cases hev : (u + v) % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hev)), hshift hev]
    have hev' := hev_iff.mp hev
    have hu : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    have hv : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;> try omega
    all_goals
      rw [hu, hv]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, chi2Odd, unitPrimary, eMod_four_val]
      apply Complex.ext <;> simp <;> ring
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hev h))]
    have hev' : (u % 4 + v % 4) % 2 ≠ 0 := mt hev_iff.mpr hev
    have hu : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    have hv : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;> try omega
    all_goals
      rw [hu, hv]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, chi2Odd, unitPrimary, eMod_four_val]
      norm_num

/-- CRT helper: for coprime `m₁ m₂`, summing over `Finset.range (m₁ * m₂)` of a product
of periodic functions factors into the product of the two range sums. -/
lemma sum_range_mul_crt {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (f : ℤ → ℂ) (hf : ∀ x y, (m₁ : ℤ) ∣ x - y → f x = f y)
    (g : ℤ → ℂ) (hg : ∀ x y, (m₂ : ℤ) ∣ x - y → g x = g y) :
    ∑ a ∈ Finset.range (m₁ * m₂), f a * g a =
      (∑ a₁ ∈ Finset.range m₁, f ((m₂ : ℤ) * a₁)) *
      (∑ a₂ ∈ Finset.range m₂, g ((m₁ : ℤ) * a₂)) := by
  by_cases hm1 : m₁ = 0
  · subst hm1; simp
  by_cases hm2 : m₂ = 0
  · subst hm2; simp
  have : NeZero m₁ := ⟨hm1⟩
  have : NeZero m₂ := ⟨hm2⟩
  have : NeZero (m₁ * m₂) := ⟨mul_ne_zero hm1 hm2⟩
  let φ : ZMod m₁ × ZMod m₂ → ZMod (m₁ * m₂) :=
    fun p => ((m₂ : ℤ) * (p.1.val : ℤ) + (m₁ : ℤ) * (p.2.val : ℤ) : ℤ)
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [ZMod.card]⟩
    intro p q hpq
    have hdvd : ((m₁ * m₂ : ℕ) : ℤ) ∣
        ((m₂ : ℤ) * (p.1.val : ℤ) + (m₁ : ℤ) * (p.2.val : ℤ)) -
        ((m₂ : ℤ) * (q.1.val : ℤ) + (m₁ : ℤ) * (q.2.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [φ] using sub_eq_zero.mpr hpq
    have h1 : (m₁ : ℤ) ∣ (m₂ : ℤ) * ((p.1.val : ℤ) - (q.1.val : ℤ)) := by
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(m₂ : ℤ) * k - ((p.2.val : ℤ) - (q.2.val : ℤ)), ?_⟩
      push_cast at hk; linarith
    have h2 : (m₂ : ℤ) ∣ (m₁ : ℤ) * ((p.2.val : ℤ) - (q.2.val : ℤ)) := by
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(m₁ : ℤ) * k - ((p.1.val : ℤ) - (q.1.val : ℤ)), ?_⟩
      push_cast at hk; linarith
    have h1' : (m₁ : ℤ) ∣ (p.1.val : ℤ) - (q.1.val : ℤ) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)).dvd_of_dvd_mul_left h1
    have h2' : (m₂ : ℤ) ∣ (p.2.val : ℤ) - (q.2.val : ℤ) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop.symm)).dvd_of_dvd_mul_left h2
    ext1
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₁).mpr h1'
      push_cast at this; simp only [ZMod.natCast_zmod_val] at this
      exact sub_eq_zero.mp this
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₂).mpr h2'
      push_cast at this; simp only [ZMod.natCast_zmod_val] at this
      exact sub_eq_zero.mp this
  have hsum_range : ∀ {M : ℕ} [NeZero M] (F : ℤ → ℂ),
      (∀ x y, (M : ℤ) ∣ x - y → F x = F y) →
      ∑ a ∈ Finset.range M, F a = ∑ x : ZMod M, F x.val := by
    intro M hM F _
    cases M with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ M =>
      rw [← Fin.sum_univ_eq_sum_range (fun a => F a)]
      rfl
  rw [hsum_range (fun a => f a * g a) (fun x y hxy => by
        rw [hf x y (dvd_trans ⟨m₂, by push_cast; ring⟩ hxy),
            hg x y (dvd_trans ⟨m₁, by push_cast; ring⟩ hxy)]),
      hsum_range (fun a₁ => f ((m₂ : ℤ) * a₁)) (fun x y hxy => hf _ _ (by
        obtain ⟨k, hk⟩ := hxy; exact ⟨(m₂ : ℤ) * k, by linear_combination (m₂ : ℤ) * hk⟩)),
      hsum_range (fun a₂ => g ((m₁ : ℤ) * a₂)) (fun x y hxy => hg _ _ (by
        obtain ⟨k, hk⟩ := hxy; exact ⟨(m₁ : ℤ) * k, by linear_combination (m₁ : ℤ) * hk⟩))]
  rw [← Fintype.sum_equiv (Equiv.ofBijective φ hbij) (fun p => f ((φ p).val) * g ((φ p).val))
        (fun z => f z.val * g z.val) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  have hdvd_φ : ((m₁ * m₂ : ℕ) : ℤ) ∣
      ((φ (a₁, a₂)).val : ℤ) - ((m₂ : ℤ) * (a₁.val : ℤ) + (m₁ : ℤ) * (a₂.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : ((((φ (a₁, a₂)).val : ℤ) : ZMod (m₁ * m₂))) = φ (a₁, a₂) := by simp
    rw [Int.cast_sub, h0]
    simp [φ]
  have hmod1 : (m₁ : ℤ) ∣ ((φ (a₁, a₂)).val : ℤ) - (m₂ : ℤ) * (a₁.val : ℤ) := by
    obtain ⟨k, hk⟩ := hdvd_φ
    exact ⟨(m₂ : ℤ) * k + (a₂.val : ℤ), by push_cast at hk; linarith⟩
  have hmod2 : (m₂ : ℤ) ∣ ((φ (a₁, a₂)).val : ℤ) - (m₁ : ℤ) * (a₂.val : ℤ) := by
    obtain ⟨k, hk⟩ := hdvd_φ
    exact ⟨(m₁ : ℤ) * k + (a₁.val : ℤ), by push_cast at hk; linarith⟩
  rw [hf _ _ hmod1, hg _ _ hmod2]

end CongruentNumbers
