import CongruentNumbers.Basic
import CongruentNumbers.HeckePrimePowers
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Phase 2H (Part 1) — Local Reduction & Minimal Models of `E_n : y² = x³ - n² x`

For every finite place `v : HeightOneSpectrum (𝓞 ℚ)` with prime `p := v.natGenerator`:
1. `residueFieldEquiv v : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p`
   and `card_residueField_eq v : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p`.
2. `localPolynomial_congruentCurve`: for squarefree `n > 0`:
   - if `p ∣ 2 * n`, `localPolynomial = 1` (additive reduction);
   - if `¬ (p ∣ 2 * n)`, `localPolynomial = 1 - C a_p * X + C p * X ^ 2` (good reduction).
-/

namespace CongruentNumbers

open IsDedekindDomain NumberField Polynomial WithZero Multiplicative

/-- Residue field of `v.adicCompletionIntegers ℚ` is isomorphic to `ZMod (v.natGenerator)`. -/
noncomputable def residueFieldEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    letI : Fact (Rat.HeightOneSpectrum.natGenerator v).Prime :=
      ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
    IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      ZMod (Rat.HeightOneSpectrum.natGenerator v) :=
  letI : Fact (Nat.Prime ↑(Rat.HeightOneSpectrum.primesEquiv v)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  (IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
    PadicInt.residueField

lemma card_residueField_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      Rat.HeightOneSpectrum.natGenerator v := by
  have : Fact (Rat.HeightOneSpectrum.natGenerator v).Prime :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  rw [Nat.card_congr (residueFieldEquiv v).toEquiv, Nat.card_zmod]

lemma irreducible_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    Irreducible (Rat.HeightOneSpectrum.natGenerator v : v.adicCompletionIntegers ℚ) := by
  have : Fact (Nat.Prime ↑(Rat.HeightOneSpectrum.primesEquiv v)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have : Fact (Rat.HeightOneSpectrum.natGenerator v).Prime :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  have hirr : Irreducible ((Rat.HeightOneSpectrum.natGenerator v : ℕ) :
      ℤ_[Rat.HeightOneSpectrum.primesEquiv v]) := PadicInt.irreducible_p
  refine ⟨fun hu => hirr.not_isUnit (by simpa [map_natCast] using hu.map e.toRingHom),
    fun a b hab => ?_⟩
  have hmap : ((Rat.HeightOneSpectrum.natGenerator v : ℕ) :
      ℤ_[Rat.HeightOneSpectrum.primesEquiv v]) = e a * e b := by
    have := congrArg e hab; simpa [map_natCast] using this
  rcases hirr.isUnit_or_isUnit hmap with ha | hb
  · exact Or.inl (by simpa using ha.map e.symm.toRingHom)
  · exact Or.inr (by simpa using hb.map e.symm.toRingHom)

lemma valuation_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (Rat.HeightOneSpectrum.natGenerator v : v.adicCompletion ℚ) =
      WithZero.exp (-1 : ℤ) := by
  have hirr := irreducible_natGenerator v
  have hspan : (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).asIdeal =
      Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : v.adicCompletionIntegers ℚ)} :=
    hirr.maximalIdeal_eq
  have hcast : (Rat.HeightOneSpectrum.natGenerator v : v.adicCompletion ℚ) =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
        (Rat.HeightOneSpectrum.natGenerator v : v.adicCompletionIntegers ℚ) :=
    (map_natCast _ _).symm
  rw [hcast, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton _ hirr.ne_zero hspan

lemma valuation_natCast_eq_one_of_not_dvd (v : HeightOneSpectrum (𝓞 ℚ)) {m : ℕ}
    (hm : ¬ (Rat.HeightOneSpectrum.natGenerator v ∣ m)) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (m : v.adicCompletion ℚ) = 1 := by
  have : Fact (Rat.HeightOneSpectrum.natGenerator v).Prime :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have hnotmem : (m : v.adicCompletionIntegers ℚ) ∉
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).asIdeal := by
    intro hmem
    have h0 : IsLocalRing.residue (v.adicCompletionIntegers ℚ) (m : v.adicCompletionIntegers ℚ) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    have hz : (m : ZMod (Rat.HeightOneSpectrum.natGenerator v)) = 0 := by
      have := congrArg (residueFieldEquiv v) h0; simpa using this
    exact hm ((ZMod.natCast_eq_zero_iff m _).mp hz)
  have hcast : (m : v.adicCompletion ℚ) =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
        (m : v.adicCompletionIntegers ℚ) := (map_natCast _ _).symm
  rw [hcast, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact hnotmem

lemma valuation_natCast_eq (v : HeightOneSpectrum (𝓞 ℚ)) {m : ℕ} (hm : m ≠ 0) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (m : v.adicCompletion ℚ) =
      WithZero.exp (-(padicValNat (Rat.HeightOneSpectrum.natGenerator v) m : ℤ)) := by
  set p := Rat.HeightOneSpectrum.natGenerator v
  have : Fact p.Prime := ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  set k := padicValNat p m
  obtain ⟨r, hr⟩ := (pow_padicValNat_dvd (p := p) (n := m))
  have hpr : ¬ (p ∣ r) := by
    intro hdiv
    have h1 : p ^ (k + 1) ∣ m := by rw [hr, pow_succ]; exact mul_dvd_mul_left (p ^ k) hdiv
    have hle := (padicValNat_dvd_iff_le hm).mp h1
    omega
  have hmul : (m : v.adicCompletion ℚ) = (p : v.adicCompletion ℚ) ^ k * (r : v.adicCompletion ℚ) := by
    rw [hr]; push_cast; rfl
  rw [hmul, map_mul, map_pow, valuation_natGenerator v, valuation_natCast_eq_one_of_not_dvd v hpr,
    mul_one, ← WithZero.exp_nsmul]
  simp

/-- Any integral Weierstrass curve over the specified completion of `𝓞 ℚ` at `2` cannot have `val(c₄) = exp(-2)`. -/
lemma not_val_c4_eq_neg_two (v : HeightOneSpectrum (𝓞 ℚ))
    (hp2 : Rat.HeightOneSpectrum.natGenerator v = 2)
    (I : WeierstrassCurve (v.adicCompletionIntegers ℚ)) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) I.c₄) ≠
      WithZero.exp (-2 : ℤ) := by
  let val := (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
    (v.adicCompletion ℚ)
  let φ := algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
  change val (φ I.c₄) ≠ WithZero.exp (-2 : ℤ)
  have h2 : val (2 : v.adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
    simpa [val, hp2] using valuation_natGenerator v
  have hle1 : ∀ x : v.adicCompletionIntegers ℚ, val (φ x) ≤ 1 := fun x => by
    rw [HeightOneSpectrum.valuation_of_algebraMap]; exact HeightOneSpectrum.intValuation_le_one _ x
  have hval_c4 : φ I.c₄ = (φ I.a₁ ^ 2 + 4 * φ I.a₂) ^ 2 - 24 * φ I.b₄ := by
    have h1 : I.c₄ = (I.a₁ ^ 2 + 4 * I.a₂) ^ 2 - 24 * I.b₄ := by
      simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂]
    rw [h1]; simp only [map_sub, map_pow, map_add, map_mul, map_ofNat]
  have h4 : val (4 : v.adicCompletion ℚ) = WithZero.exp (-2 : ℤ) := by
    rw [show (4 : v.adicCompletion ℚ) = 2 ^ 2 by norm_num, map_pow, h2, ← WithZero.exp_nsmul]; norm_num
  have h24 : val (24 : v.adicCompletion ℚ) = WithZero.exp (-3 : ℤ) := by
    have h3 : val (3 : v.adicCompletion ℚ) = 1 := by
      have : ¬ (Rat.HeightOneSpectrum.natGenerator v ∣ 3) := by rw [hp2]; decide
      exact_mod_cast valuation_natCast_eq_one_of_not_dvd v this
    rw [show (24 : v.adicCompletion ℚ) = 2 ^ 3 * 3 by norm_num, map_mul, map_pow, h2, h3, mul_one,
      ← WithZero.exp_nsmul]; norm_num
  have h24b4 : val (24 * φ I.b₄) ≤ WithZero.exp (-3 : ℤ) := by
    rw [map_mul, h24]; exact mul_le_of_le_one_right zero_le (hle1 I.b₄)
  by_cases ha1 : val (φ I.a₁) = 1
  · have hb2_1 : val (φ I.a₁ ^ 2) = 1 := by rw [map_pow, ha1, one_pow]
    have h4a2 : val (4 * φ I.a₂) < 1 := by
      rw [map_mul, h4]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hle1 I.a₂))
        (WithZero.exp_lt_exp.mpr (by norm_num))
    have hb2 : val (φ I.a₁ ^ 2 + 4 * φ I.a₂) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left val (hb2_1.symm ▸ h4a2), hb2_1]
    have hb2_sq : val ((φ I.a₁ ^ 2 + 4 * φ I.a₂) ^ 2) = 1 := by rw [map_pow, hb2, one_pow]
    have h24_lt : val (24 * φ I.b₄) < 1 :=
      lt_of_le_of_lt h24b4 (WithZero.exp_lt_exp.mpr (by norm_num))
    rw [hval_c4, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left val (by rw [Valuation.map_neg, hb2_sq]; exact h24_lt), hb2_sq]
    intro heq
    have h0 : (0 : ℤ) = -2 := WithZero.exp_injective (by simp at heq)
    omega
  · have ha1_lt : val (φ I.a₁) < 1 := lt_of_le_of_ne (hle1 I.a₁) ha1
    have ha1_le : val (φ I.a₁) ≤ WithZero.exp (-1 : ℤ) := by
      by_cases h0 : val (φ I.a₁) = 0
      · rw [h0]; exact zero_le
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
        have hm : val (φ I.a₁) = WithZero.exp (Multiplicative.toAdd k) := by
          simpa [WithZero.exp] using hk.symm
        have hklt : Multiplicative.toAdd k < 0 :=
          WithZero.exp_lt_exp.mp (by rw [← hm]; simpa using ha1_lt)
        rw [hm]; exact WithZero.exp_le_exp.mpr (by omega)
    have hb2_le : val (φ I.a₁ ^ 2 + 4 * φ I.a₂) ≤ WithZero.exp (-2 : ℤ) := by
      refine le_trans (Valuation.map_add val _ _) (max_le ?_ ?_)
      · rw [map_pow]
        calc val (φ I.a₁) ^ 2 ≤ WithZero.exp (-1 : ℤ) ^ 2 := by gcongr; exact zero_le
          _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
      · rw [map_mul, h4]; exact mul_le_of_le_one_right zero_le (hle1 I.a₂)
    have hb2sq_le : val ((φ I.a₁ ^ 2 + 4 * φ I.a₂) ^ 2) ≤ WithZero.exp (-4 : ℤ) := by
      rw [map_pow]
      calc val (φ I.a₁ ^ 2 + 4 * φ I.a₂) ^ 2 ≤ WithZero.exp (-2 : ℤ) ^ 2 := by
            gcongr; exact zero_le
        _ = WithZero.exp (-4 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
    have hc4_le : val (φ I.c₄) ≤ WithZero.exp (-3 : ℤ) := by
      rw [hval_c4, sub_eq_add_neg]
      refine le_trans (Valuation.map_add val _ _) (max_le ?_ (by rw [Valuation.map_neg]; exact h24b4))
      exact le_trans hb2sq_le (WithZero.exp_le_exp.mpr (by norm_num))
    intro heq; rw [heq] at hc4_le
    have := WithZero.exp_le_exp.mp hc4_le; omega

/-- Point count of an elliptic curve is invariant under `VariableChange` over a field. -/
lemma card_point_variableChange {F : Type*} [Field F] (C : WeierstrassCurve.VariableChange F)
    (W : WeierstrassCurve F) [W.IsElliptic] [(C • W).IsElliptic] :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have heq_iff : ∀ x y : F, (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
    intro x y
    simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆,
      Units.val_inv_eq_inv_val]
    have hpoly :
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) *
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
        (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
          W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) =
        (C.u : F) ^ 6 * (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
          (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
          (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
            (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
              3 * C.r ^ 2 - 2 * C.s * C.t) * x +
            (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
              C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁))) := by
      field_simp [hu]; ring
    constructor <;> intro h
    · have h0 := sub_eq_zero.mpr h; rw [h0, mul_zero] at hpoly; exact sub_eq_zero.mp hpoly
    · have h0 := sub_eq_zero.mpr h; rw [h0] at hpoly
      exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly.symm).resolve_left (pow_ne_zero 6 hu))
  have hequiv : {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨((C.u : F) ^ 2 * x + C.r, (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t),
          (heq_iff x y).mp h⟩
      invFun := fun ⟨⟨X, Y⟩, h⟩ =>
        ⟨((C.u : F)⁻¹ ^ 2 * (X - C.r), (C.u : F)⁻¹ ^ 3 * (Y - C.s * (X - C.r) - C.t)),
          (heq_iff _ _).mpr (by
            have h1 : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (X - C.r)) + C.r = X := by field_simp [hu]; ring
            have h2 : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (Y - C.s * (X - C.r) - C.t)) +
                (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (X - C.r)) + C.t = Y := by field_simp [hu]; ring
            rwa [h1, h2])⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> dsimp <;> (field_simp [hu]; ring)
      right_inv := fun ⟨⟨X, Y⟩, _⟩ => by ext <;> dsimp <;> (field_simp [hu]; ring) }
  exact Nat.card_congr (((C • W).toAffine.pointEquiv.trans (Equiv.optionCongr hequiv)).trans
    W.toAffine.pointEquiv.symm)

/-- Point count of an elliptic curve is invariant under field isomorphism `e : F ≃+* F'`. -/
lemma card_point_map_ringEquiv {F F' : Type*} [Field F] [Field F'] (e : F ≃+* F')
    (W : WeierstrassCurve F) [W.IsElliptic] [(W.map e.toRingHom).IsElliptic] :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have hequiv : {xy : F' × F' // (W.map e.toRingHom).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨(e.symm x, e.symm y), (W.toAffine.map_equation (f := e.toRingHom) e.injective _ _).mp (by
          simpa using h)⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ => ⟨(e x, e y), WeierstrassCurve.Affine.Equation.map e.toRingHom h⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp }
  exact Nat.card_congr (((W.map e.toRingHom).toAffine.pointEquiv.trans
    (Equiv.optionCongr hequiv)).trans W.toAffine.pointEquiv.symm)

lemma localPolynomial_eq_one_of_hasAdditiveReduction {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasAdditiveReduction R) :
    W.localPolynomial R = 1 := by
  unfold WeierstrassCurve.localPolynomial
  have h1 := h.not_hasGoodReduction
  have h2 := h.not_hasMultiplicativeReduction
  have h3 : ¬ (W.minimal R).HasSplitMultiplicativeReduction R := fun hs => h2 hs.toHasMultiplicativeReduction
  simp [h1, h2, h3]

lemma localPolynomial_eq_of_hasGoodReduction {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R =
      1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)) * X +
      Polynomial.C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  simp [h]

/-- Explicit evaluation of `localPolynomial` for `E_n : y² = x³ - n² x` at every finite place `v`. -/
theorem localPolynomial_congruentCurve {n : ℕ} (hn : Squarefree n) (hn0 : 0 < n)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    letI : Fact (Rat.HeightOneSpectrum.natGenerator v).Prime :=
      ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
    let p := Rat.HeightOneSpectrum.natGenerator v
    let W := (congruentCurve n).baseChange (v.adicCompletion ℚ)
    let R := v.adicCompletionIntegers ℚ
    W.localPolynomial R =
      if p ∣ 2 * n then 1
      else 1 - C ((p : ℤ) + 1 - (Nat.card (congruentCurveMod n p).Point : ℤ)) * X + C (p : ℤ) * X ^ 2 := by
  dsimp only
  set p := Rat.HeightOneSpectrum.natGenerator v
  set W := (congruentCurve n).baseChange (v.adicCompletion ℚ)
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v
  have : Fact p.Prime := ⟨hp⟩
  have : CharZero (v.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
  let val := (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ)
  let WR : WeierstrassCurve (v.adicCompletionIntegers ℚ) :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -((n : v.adicCompletionIntegers ℚ) ^ 2), a₆ := 0 }
  have hWR : WR.baseChange (v.adicCompletion ℚ) = W := by ext <;> simp [WR, W, congruentCurve]
  have hWint : W.IsIntegral (v.adicCompletionIntegers ℚ) := ⟨⟨WR, hWR.symm⟩⟩
  have hWΔ : W.Δ = (64 : v.adicCompletion ℚ) * (n : v.adicCompletion ℚ) ^ 6 := by
    simp [W, congruentCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hWc4 : W.c₄ = (48 : v.adicCompletion ℚ) * (n : v.adicCompletion ℚ) ^ 2 := by
    simp [W, congruentCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  let W' := W.minimal (v.adicCompletionIntegers ℚ)
  let C := (W.exists_isMinimal (v.adicCompletionIntegers ℚ)).choose
  have hW'eq : W' = C • W := rfl
  have hW'min : W'.IsMinimal (v.adicCompletionIntegers ℚ) := inferInstance
  have hΔ_ge : val W.Δ ≤ val W'.Δ := by
    have hmax := hW'min.val_Δ_maximal
    have h1 : C⁻¹ • W' = W := by rw [hW'eq, inv_smul_smul]
    have h2 : WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (C⁻¹ • W') := h1.symm ▸ hWint
    by_contra hlt
    push Not at hlt
    have hge : WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ)
          ((1 : WeierstrassCurve.VariableChange (v.adicCompletion ℚ)) • W') ≤
        WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) (C⁻¹ • W') := by
      rw [one_smul, h1]
      change (WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) W' : ℤᵐ⁰) ≤
        (WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) W : ℤᵐ⁰)
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (v.adicCompletionIntegers ℚ) W',
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (v.adicCompletionIntegers ℚ) W]
      exact le_of_lt hlt
    have hback := hmax.2 h2 hge
    dsimp only at hback
    rw [one_smul, h1] at hback
    have hback' : (WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) W : ℤᵐ⁰) ≤
        (WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) W' : ℤᵐ⁰) := hback
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (v.adicCompletionIntegers ℚ) W',
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (v.adicCompletionIntegers ℚ) W] at hback'
    exact not_lt_of_ge hback' hlt
  have hΔ_le1 : val W'.Δ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq (v.adicCompletionIntegers ℚ) W', HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one _ _
  obtain ⟨e, he⟩ : ∃ e : ℤ, val (C.u : v.adicCompletion ℚ) = WithZero.exp (-e) := by
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (val.ne_zero_iff.mpr C.u.ne_zero)
    exact ⟨-Multiplicative.toAdd k, by simpa [WithZero.exp] using hk.symm⟩
  have hval_uinv : val (↑C.u⁻¹ : v.adicCompletion ℚ) = WithZero.exp e := by
    have h1 : val (C.u : v.adicCompletion ℚ) * val (↑C.u⁻¹ : v.adicCompletion ℚ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [he] at h1
    have h2 : WithZero.exp (-e) * WithZero.exp e = 1 := by rw [← WithZero.exp_add]; simp
    exact mul_left_cancel₀ WithZero.exp_ne_zero (h1.trans h2.symm)
  have hW'Δ : val W'.Δ = WithZero.exp (12 * e) * val W.Δ := by
    rw [hW'eq, WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hval_uinv, ← WithZero.exp_nsmul]; simp
  have hW'c4 : val W'.c₄ = WithZero.exp (4 * e) * val W.c₄ := by
    rw [hW'eq, WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hval_uinv, ← WithZero.exp_nsmul]; simp
  have hWΔ_ne0 : val W.Δ ≠ 0 := by
    rw [hWΔ, map_mul, map_pow]
    exact mul_ne_zero (val.ne_zero_iff.mpr (by norm_num))
      (pow_ne_zero 6 (val.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (by omega))))
  have he_nonneg : 0 ≤ e := by
    rw [hW'Δ] at hΔ_ge
    have h1 : WithZero.exp (0 : ℤ) * val W.Δ ≤ WithZero.exp (12 * e) * val W.Δ := by simpa using hΔ_ge
    have hpos : (0 : ℤᵐ⁰) < val W.Δ := zero_lt_iff.mpr hWΔ_ne0
    have := WithZero.exp_le_exp.mp (le_of_mul_le_mul_right h1 hpos); omega
  have hval_WΔ : val W.Δ = WithZero.exp (-((padicValNat p 64 + 6 * padicValNat p n : ℕ) : ℤ)) := by
    rw [hWΔ, map_mul, map_pow, show (64 : v.adicCompletion ℚ) = ((64 : ℕ) : v.adicCompletion ℚ) by norm_num,
      valuation_natCast_eq v (by norm_num : (64 : ℕ) ≠ 0),
      valuation_natCast_eq v (by omega : n ≠ 0), ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1; push_cast; ring
  have hval_Wc4 : val W.c₄ = WithZero.exp (-((padicValNat p 48 + 2 * padicValNat p n : ℕ) : ℤ)) := by
    rw [hWc4, map_mul, map_pow, show (48 : v.adicCompletion ℚ) = ((48 : ℕ) : v.adicCompletion ℚ) by norm_num,
      valuation_natCast_eq v (by norm_num : (48 : ℕ) ≠ 0),
      valuation_natCast_eq v (by omega : n ≠ 0), ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1; push_cast; ring
  have hvp_n_le1 : padicValNat p n ≤ 1 := by
    by_contra hgt
    have hdvd : p * p ∣ n := by rw [← sq]; exact dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
    exact hp.ne_one (Nat.isUnit_iff.mp (hn p hdvd))
  by_cases hbad : p ∣ 2 * n
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hbad))]
    have he0 : e = 0 := by
      rw [hW'Δ, hval_WΔ, ← WithZero.exp_add] at hΔ_le1
      have hineq : 12 * e + -((padicValNat p 64 + 6 * padicValNat p n : ℕ) : ℤ) ≤ 0 :=
        WithZero.exp_le_exp.mp (by simpa using hΔ_le1)
      by_cases hp2 : p = 2
      · have h64 : padicValNat p 64 = 6 := by
          rw [hp2, show (64 : ℕ) = 2 ^ 6 by norm_num, padicValNat.prime_pow]
        have h48 : padicValNat p 48 = 4 := by
          rw [hp2, show (48 : ℕ) = 2 ^ 4 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
            padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
        by_cases hvn : padicValNat p n = 0
        · omega
        · have hvn1 : padicValNat p n = 1 := by omega
          rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
          · rfl
          · exfalso
            have hc4_2 : val W'.c₄ = WithZero.exp (-2 : ℤ) := by
              rw [hW'c4, hval_Wc4, h48, hvn1, ← WithZero.exp_add]; congr 1
            rw [← WeierstrassCurve.integralModel_c₄_eq (v.adicCompletionIntegers ℚ) W'] at hc4_2
            exact not_val_c4_eq_neg_two v hp2 (W'.integralModel (v.adicCompletionIntegers ℚ)) hc4_2
      · have h64 : padicValNat p 64 = 0 := padicValNat.eq_zero_of_not_dvd fun hd =>
          hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 from hd))) hp.two_le)
        omega
    have hbad_pos : 0 < padicValNat p 64 + 6 * padicValNat p n ∧
        0 < padicValNat p 48 + 2 * padicValNat p n := by
      by_cases hp2 : p = 2
      · have h64 : padicValNat p 64 = 6 := by
          rw [hp2, show (64 : ℕ) = 2 ^ 6 by norm_num, padicValNat.prime_pow]
        have h48 : padicValNat p 48 = 4 := by
          rw [hp2, show (48 : ℕ) = 2 ^ 4 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
            padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
        omega
      · have hpn : p ∣ n := (hp.dvd_mul.mp hbad).resolve_left fun h2 =>
          hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2) hp.two_le)
        have hvn : 1 ≤ padicValNat p n := one_le_padicValNat_of_dvd (by omega) hpn
        omega
    have hadd : W'.HasAdditiveReduction (v.adicCompletionIntegers ℚ) :=
      { toIsMinimal := hW'min
        badReduction := by
          rw [hW'Δ, he0, mul_zero, WithZero.exp_zero, one_mul, hval_WΔ]
          exact WithZero.exp_lt_exp.mpr (by omega)
        additiveReduction := by
          rw [hW'c4, he0, mul_zero, WithZero.exp_zero, one_mul, hval_Wc4]
          exact WithZero.exp_lt_exp.mpr (by omega) }
    exact localPolynomial_eq_one_of_hasAdditiveReduction W hadd
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hbad h))]
    have hp2 : p ≠ 2 := fun h => hbad (h ▸ dvd_mul_right 2 n)
    have hpn : ¬ (p ∣ n) := fun h => hbad (dvd_mul_of_dvd_right h 2)
    have h64 : padicValNat p 64 = 0 := padicValNat.eq_zero_of_not_dvd fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 from hd))) hp.two_le)
    have hvn : padicValNat p n = 0 := padicValNat.eq_zero_of_not_dvd hpn
    have hWΔ_1 : val W.Δ = 1 := by rw [hval_WΔ, h64, hvn]; simp
    have hW'Δ_1 : val W'.Δ = 1 := le_antisymm hΔ_le1 (hWΔ_1 ▸ hΔ_ge)
    have he0 : e = 0 := by
      rw [hW'Δ, hWΔ_1, mul_one] at hW'Δ_1
      have := WithZero.exp_injective (by simpa using hW'Δ_1 : WithZero.exp (12 * e) = WithZero.exp (0 : ℤ))
      omega
    have hgood : W'.HasGoodReduction (v.adicCompletionIntegers ℚ) :=
      { toIsMinimal := hW'min, goodReduction := hW'Δ_1 }
    have hCu_unit : ∃ u : (v.adicCompletionIntegers ℚ)ˣ,
        algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) u = C.u := by
      have h1 : val (C.u : v.adicCompletion ℚ) = 1 := by rw [he, he0]; simp
      obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (le_of_eq h1)
      have hxU : IsUnit x := by
        by_contra hnu
        have hlt : val (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) x) < 1 := by
          rw [HeightOneSpectrum.valuation_lt_one_iff_mem]
          exact (IsLocalRing.mem_maximalIdeal x).mpr hnu
        rw [hx, h1] at hlt; exact lt_irrefl _ hlt
      obtain ⟨u, rfl⟩ := hxU; exact ⟨u, hx⟩
    obtain ⟨uR, huR⟩ := hCu_unit
    have hval2 : val (2 : v.adicCompletion ℚ) = 1 := by
      have h2ne : ¬ (p ∣ 2) := fun hd => hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hd) hp.two_le)
      simpa using valuation_natCast_eq_one_of_not_dvd v h2ne
    have hval_u : val (C.u : v.adicCompletion ℚ) = 1 := by rw [he, he0]; simp
    have hval_uinv1 : val ((C.u : v.adicCompletion ℚ)⁻¹) = 1 := by
      rw [← Units.val_inv_eq_inv_val, hval_uinv, he0]; simp
    have hval_alg : ∀ x : v.adicCompletionIntegers ℚ,
        val (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) x) ≤ 1 := fun x => by
      rw [HeightOneSpectrum.valuation_of_algebraMap]; exact HeightOneSpectrum.intValuation_le_one _ _
    have hW'base := WeierstrassCurve.baseChange_integralModel_eq (v.adicCompletionIntegers ℚ) W'
    have hW'a1_le : val W'.a₁ ≤ 1 := by
      rw [← hW'base]; exact hval_alg _
    have hW'a3_le : val W'.a₃ ≤ 1 := by
      rw [← hW'base]; exact hval_alg _
    have hW'a6_le : val W'.a₆ ≤ 1 := by
      rw [← hW'base]; exact hval_alg _
    have hWa1 : W.a₁ = 0 := by simp [W, congruentCurve]
    have hWa2 : W.a₂ = 0 := by simp [W, congruentCurve]
    have hWa3 : W.a₃ = 0 := by simp [W, congruentCurve]
    have hWa6 : W.a₆ = 0 := by simp [W, congruentCurve]
    have hWa4_le : val W.a₄ ≤ 1 := by
      rw [← hWR]; exact hval_alg WR.a₄
    have hval_s : val C.s ≤ 1 := by
      have ha1 : W'.a₁ = (C.u : v.adicCompletion ℚ)⁻¹ * (2 * C.s) := by
        rw [hW'eq]; simp [WeierstrassCurve.variableChange_def, hWa1, Units.val_inv_eq_inv_val]
      have h1 := hW'a1_le
      rw [ha1, map_mul, map_mul, hval_uinv1, hval2, one_mul, one_mul] at h1; exact h1
    have hval_t : val C.t ≤ 1 := by
      have ha3 : W'.a₃ = (C.u : v.adicCompletion ℚ)⁻¹ ^ 3 * (2 * C.t) := by
        rw [hW'eq]; simp [WeierstrassCurve.variableChange_def, hWa1, hWa3, Units.val_inv_eq_inv_val]
      have h1 := hW'a3_le
      rw [ha3, map_mul, map_pow, hval_uinv1, one_pow, one_mul, map_mul, hval2, one_mul] at h1
      exact h1
    have hval_r : val C.r ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h01 : (0 : ℤᵐ⁰) < 1 := WithZero.zero_lt_coe 1
      have hrpos : (0 : ℤᵐ⁰) < val C.r := h01.trans hgt
      have hr12 : val C.r < val C.r ^ 2 := by
        calc val C.r = val C.r * 1 := (mul_one _).symm
          _ < val C.r * val C.r := mul_lt_mul_of_pos_left hgt hrpos
          _ = val C.r ^ 2 := (sq _).symm
      have hr23 : val C.r ^ 2 < val C.r ^ 3 := by
        calc val C.r ^ 2 = val C.r ^ 2 * 1 := (mul_one _).symm
          _ < val C.r ^ 2 * val C.r := mul_lt_mul_of_pos_left hgt (pow_pos hrpos 2)
          _ = val C.r ^ 3 := (pow_succ _ 2).symm
      have h1lt : (1 : ℤᵐ⁰) < val C.r ^ 3 := hgt.trans (hr12.trans hr23)
      have ht2 : val (C.t ^ 2) < val (C.r ^ 3) := by
        rw [map_pow, map_pow]
        have ht2_le : val C.t ^ 2 ≤ 1 := by
          calc val C.t ^ 2 ≤ 1 ^ 2 := pow_le_pow_left' hval_t 2
            _ = 1 := one_pow 2
        exact ht2_le.trans_lt h1lt
      have hra4 : val (C.r * W.a₄) < val (C.r ^ 3) := by
        rw [map_mul, map_pow]
        have hle1 : val C.r * val W.a₄ ≤ val C.r := mul_le_of_le_one_right zero_le hWa4_le
        exact hle1.trans_lt (hr12.trans hr23)
      have ha6 : W'.a₆ = (C.u : v.adicCompletion ℚ)⁻¹ ^ 6 * (C.r ^ 3 + (C.r * W.a₄ - C.t ^ 2)) := by
        rw [hW'eq]; simp [WeierstrassCurve.variableChange_def, hWa1, hWa2, hWa3, hWa6, Units.val_inv_eq_inv_val]; ring
      have hsub_lt : val (C.r * W.a₄ - C.t ^ 2) < val (C.r ^ 3) :=
        (Valuation.map_sub _ _ _).trans_lt (max_lt hra4 ht2)
      have hsum : val (C.r ^ 3 + (C.r * W.a₄ - C.t ^ 2)) = val (C.r ^ 3) :=
        Valuation.map_add_eq_of_lt_left _ hsub_lt
      have h1 := hW'a6_le
      rw [ha6, map_mul, map_pow, hval_uinv1, one_pow, one_mul, hsum, map_pow] at h1
      exact not_lt_of_ge h1 h1lt
    obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_r
    obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_s
    obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_t
    let CR : WeierstrassCurve.VariableChange (v.adicCompletionIntegers ℚ) := ⟨uR, rR, sR, tR⟩
    have hCR : CR.baseChange (v.adicCompletion ℚ) = C := by
      ext <;> simp [CR, WeierstrassCurve.VariableChange.baseChange, huR, hrR, hsR, htR]
    have hint_eq : W'.integralModel (v.adicCompletionIntegers ℚ) = CR • WR := by
      have hbc : (W'.integralModel (v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ) =
          (CR • WR).baseChange (v.adicCompletion ℚ) := by
        calc (W'.integralModel (v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ)
            = W' := WeierstrassCurve.baseChange_integralModel_eq (v.adicCompletionIntegers ℚ) W'
          _ = C • W := hW'eq
          _ = CR.baseChange (v.adicCompletion ℚ) • WR.baseChange (v.adicCompletion ℚ) := by rw [hCR, hWR]
          _ = (CR • WR).baseChange (v.adicCompletion ℚ) :=
                WeierstrassCurve.map_variableChange WR CR (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))
      have hinj : Function.Injective (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) :=
        IsFractionRing.injective (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
      refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
      · exact hinj (congrArg WeierstrassCurve.a₁ hbc)
      · exact hinj (congrArg WeierstrassCurve.a₂ hbc)
      · exact hinj (congrArg WeierstrassCurve.a₃ hbc)
      · exact hinj (congrArg WeierstrassCurve.a₄ hbc)
      · exact hinj (congrArg WeierstrassCurve.a₆ hbc)
    have hred_eq : W'.reduction (v.adicCompletionIntegers ℚ) =
        (CR.map (IsLocalRing.residue (v.adicCompletionIntegers ℚ))) •
          (WR.map (IsLocalRing.residue (v.adicCompletionIntegers ℚ))) := by
      unfold WeierstrassCurve.reduction
      rw [hint_eq, ← WeierstrassCurve.map_variableChange]
    have hmod_eq : (WR.map (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).map
        (residueFieldEquiv v).toRingHom = congruentCurveMod n p := by
      ext <;> simp [WR, congruentCurveMod]
    have hEll_red : (W'.reduction (v.adicCompletionIntegers ℚ)).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := v.adicCompletionIntegers ℚ)).mp hgood
    have hEll_WR : (WR.map (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).IsElliptic := by
      rw [hred_eq] at hEll_red
      rw [WeierstrassCurve.isElliptic_iff] at hEll_red ⊢
      rw [WeierstrassCurve.variableChange_Δ] at hEll_red
      exact isUnit_of_mul_isUnit_right hEll_red
    have hEll_mod : ((WR.map (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).map
        (residueFieldEquiv v).toRingHom).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
      exact ((WeierstrassCurve.isElliptic_iff _).mp hEll_WR).map _
    have hcard_eq : Nat.card (W'.reduction (v.adicCompletionIntegers ℚ)).toAffine.Point =
        Nat.card (congruentCurveMod n p).Point := by
      calc Nat.card (W'.reduction (v.adicCompletionIntegers ℚ)).toAffine.Point
          = Nat.card ((CR.map (IsLocalRing.residue (v.adicCompletionIntegers ℚ))) •
              (WR.map (IsLocalRing.residue (v.adicCompletionIntegers ℚ)))).toAffine.Point := by
              rw [hred_eq]
        _ = Nat.card (WR.map (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).toAffine.Point :=
              card_point_variableChange _ _
        _ = Nat.card ((WR.map (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).map
              (residueFieldEquiv v).toRingHom).toAffine.Point :=
              (card_point_map_ringEquiv (residueFieldEquiv v) _).symm
        _ = Nat.card (congruentCurveMod n p).Point := by rw [hmod_eq]
    rw [localPolynomial_eq_of_hasGoodReduction W hgood, card_residueField_eq v, hcard_eq]

end CongruentNumbers
