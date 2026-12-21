import CongruentNumbers.LocalReduction

/-!
# Phase 2H (Part 2) — Global Matching `heckeCoeff n k = ((congruentCurve n).LFunction k : ℂ)`

Matches the Gaussian-integer Hecke Dirichlet coefficients `heckeCoeff n k` against Mathlib's
Hasse–Weil L-function `(congruentCurve n).LFunction k` for every squarefree `n > 0` and every `k : ℕ`:
1. `LFunction_isMultiplicative`: `(congruentCurve n).LFunction.IsMultiplicative`.
2. `LFunction_prime_pow`: extracts the `p`-local Euler factor at `p ^ e` via `tendsTo_eulerProduct_of_tendsTo`.
3. `heckeCoeff_eq_LFunction_prime_pow`: verifies the power-series inverse identity in all 3 cases
   (`p ∣ 2 * n`, `p % 4 = 3`, `p % 4 = 1`) using `LocalReduction`, `HeckePrimePowers`,
   `ap_congruentCurveMod_three_mod_four`, and `ap_congruentCurveMod_one_mod_four`.
4. `heckeCoeff_eq_LFunction`: strong induction on `k` via coprime multiplicativity.
-/

namespace CongruentNumbers

open IsDedekindDomain NumberField Polynomial ArithmeticFunction

lemma localPolynomial_constantCoeff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    PowerSeries.constantCoeff
      ((((congruentCurve n).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) : ℤ[X]) : PowerSeries ℤ) = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    PowerSeries.constantCoeff
      (((congruentCurve n).baseChange (v.adicCompletion ℚ)).localPowerSeries
        (v.adicCompletionIntegers ℚ)) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  exact PowerSeries.constantCoeff_invOfUnit _ 1

lemma LFunction_isMultiplicative (n : ℕ) :
    (congruentCurve n).LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v => ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
    (localPowerSeries_constantCoeff v n)
  rw [card_residueField_eq v]
  exact (Rat.HeightOneSpectrum.prime_natGenerator v).isPrimePow

lemma LFunction_prime_pow (n : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    let v₀ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
    (congruentCurve n).LFunction (p ^ e) =
      PowerSeries.coeff e (((congruentCurve n).baseChange (v₀.adicCompletion ℚ)).localPowerSeries
        (v₀.adicCompletionIntegers ℚ)) := by
  classical
  set v₀ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  let f : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    ((congruentCurve n).baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
  have hv₀_gen : Rat.HeightOneSpectrum.natGenerator v₀ = p := by
    have h1 := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩
    exact congrArg Subtype.val h1
  have hgen_inj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) := by
    intro v₁ v₂ h
    apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    exact Subtype.ext h
  have hf_tends : ∀ k : ℕ, ∀ᶠ v in Filter.cofinite, f v k = (1 : ArithmeticFunction ℤ) k := by
    intro k
    have hfin : {v : HeightOneSpectrum (𝓞 ℚ) | Rat.HeightOneSpectrum.natGenerator v ≤ k}.Finite :=
      (Set.finite_le_nat k).preimage hgen_inj.injOn
    have hmem : {v : HeightOneSpectrum (𝓞 ℚ) | k < Rat.HeightOneSpectrum.natGenerator v} ∈ Filter.cofinite := by
      rw [Filter.mem_cofinite]
      have hcompl : {v : HeightOneSpectrum (𝓞 ℚ) | k < Rat.HeightOneSpectrum.natGenerator v}ᶜ =
          {v : HeightOneSpectrum (𝓞 ℚ) | Rat.HeightOneSpectrum.natGenerator v ≤ k} := by
        ext v; simp [not_lt]
      rw [hcompl]; exact hfin
    filter_upwards [hmem] with v hv
    have hgt : k < Rat.HeightOneSpectrum.natGenerator v := hv
    have hq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
        Rat.HeightOneSpectrum.natGenerator v := card_residueField_eq v
    have hq1 : 1 < Rat.HeightOneSpectrum.natGenerator v :=
      (Rat.HeightOneSpectrum.prime_natGenerator v).one_lt
    unfold f WeierstrassCurve.localEulerFactor
    rw [hq]
    rcases k with _ | _ | k
    · simp
    · simp [localPowerSeries_constantCoeff]
    · rw [ArithmeticFunction.ofPowerSeries_apply hq1, Function.extend_apply', Pi.zero_apply,
        ArithmeticFunction.one_apply_ne (by omega)]
      rintro ⟨j, hj⟩
      rcases j with _ | j
      · simp at hj
      · have hle : Rat.HeightOneSpectrum.natGenerator v ≤
            Rat.HeightOneSpectrum.natGenerator v ^ (j + 1) :=
          Nat.le_self_pow (by omega) _
        omega
  have hev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hf_tends (p ^ e)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  set s := insert v₀ s₀
  have hs_eq : (∏ v ∈ s, f v) (p ^ e) = (congruentCurve n).LFunction (p ^ e) :=
    hs₀ s (Finset.subset_insert v₀ s₀)
  have hnot_v₀ : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ t →
      ∀ j : ℕ, (∏ v ∈ t, f v) (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro j; simp
    | insert v t hvt ih =>
      intro j
      have hvv₀ : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t)
      have hv₀_nt : v₀ ∉ t := fun h => ht (Finset.mem_insert_of_mem h)
      have hq_ne_p : Rat.HeightOneSpectrum.natGenerator v ≠ p := by
        intro hq; exact hvv₀ (hgen_inj (hq.trans hv₀_gen.symm))
      have hfv_one : ∀ m : ℕ, f v (p ^ m) = (1 : ArithmeticFunction ℤ) (p ^ m) := by
        intro m
        have hq := card_residueField_eq v
        have hqp : (Rat.HeightOneSpectrum.natGenerator v).Prime := Rat.HeightOneSpectrum.prime_natGenerator v
        unfold f WeierstrassCurve.localEulerFactor
        rw [hq]
        rcases m with _ | m
        · simp [localPowerSeries_constantCoeff]
        · rw [ArithmeticFunction.ofPowerSeries_apply hqp.one_lt, Function.extend_apply',
            Pi.zero_apply, ArithmeticFunction.one_apply_ne (Nat.ne_of_gt (one_lt_pow₀ hp.one_lt (by omega)))]
          rintro ⟨a, ha⟩
          rcases a with _ | a
          · have : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (by omega); simp at ha; omega
          · have hdvd : Rat.HeightOneSpectrum.natGenerator v ∣ p ^ (m + 1) := by
              rw [← ha]; exact dvd_pow_self _ (by omega)
            have hdiv_p := hqp.dvd_of_dvd_pow hdvd
            exact hq_ne_p ((hp.eq_one_or_self_of_dvd _ hdiv_p).resolve_left hqp.ne_one)
      rw [Finset.prod_insert hvt, ArithmeticFunction.mul_apply,
        ← one_mul (1 : ArithmeticFunction ℤ), ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : d.1 ∣ p ^ j := Nat.fst_mem_divisors_of_mem_antidiagonal hd |> Nat.dvd_of_mem_divisors
      have hd2 : d.2 ∣ p ^ j := Nat.snd_mem_divisors_of_mem_antidiagonal hd |> Nat.dvd_of_mem_divisors
      obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hd1
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hd2
      rw [ha, hb, hfv_one a, ih hv₀_nt b]
  rw [← hs_eq]
  have hs_split : ∏ v ∈ s, f v = f v₀ * ∏ v ∈ s₀.erase v₀, f v := by
    have : s = insert v₀ (s₀.erase v₀) := by ext x; simp [s]; tauto
    rw [this, Finset.prod_insert (Finset.notMem_erase v₀ s₀)]
  rw [hs_split, ArithmeticFunction.mul_apply]
  have hsum : ∑ d ∈ Nat.divisorsAntidiagonal (p ^ e), f v₀ d.1 * (∏ v ∈ s₀.erase v₀, f v) d.2 =
      f v₀ (p ^ e) := by
    have h1 : ∀ d ∈ Nat.divisorsAntidiagonal (p ^ e),
        f v₀ d.1 * (∏ v ∈ s₀.erase v₀, f v) d.2 =
        f v₀ d.1 * (1 : ArithmeticFunction ℤ) d.2 := fun d hd => by
      have hd2 := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hd)
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hd2
      rw [hb, hnot_v₀ _ (Finset.notMem_erase v₀ s₀) b]
    rw [Finset.sum_congr rfl h1, ← ArithmeticFunction.mul_apply, mul_one]
  rw [hsum]
  unfold f WeierstrassCurve.localEulerFactor
  rw [card_residueField_eq v₀, hv₀_gen]
  exact ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt _ e

/-- Power-series inverse check for the quadratic Euler factor `1 - (α + β) X + α β X²`. -/
lemma quadratic_euler_mul_eq_one (α β : ℂ) :
    (1 - PowerSeries.C (α + β) * PowerSeries.X + PowerSeries.C (α * β) * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun e => ∑ j ∈ Finset.range (e + 1), α ^ j * β ^ (e - j)) = 1 := by
  set S : ℕ → ℂ := fun e => ∑ j ∈ Finset.range (e + 1), α ^ j * β ^ (e - j)
  have hrec : ∀ e : ℕ, S (e + 2) - (α + β) * S (e + 1) + (α * β) * S e = 0 := by
    intro e
    have hS1 : ∀ m : ℕ, S (m + 1) = α ^ (m + 1) + β * S m := fun m => by
      unfold S
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ m := by have := Finset.mem_range.mp hj; omega
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']; ring
    rw [hS1 (e + 1), hS1 e]; ring
  ext e
  have hexpand :
      (1 - PowerSeries.C (α + β) * PowerSeries.X + PowerSeries.C (α * β) * PowerSeries.X ^ 2) *
        PowerSeries.mk S =
      PowerSeries.mk S - PowerSeries.C (α + β) * (PowerSeries.mk S * PowerSeries.X) +
        PowerSeries.C (α * β) * (PowerSeries.mk S * PowerSeries.X * PowerSeries.X) := by ring
  rw [hexpand, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  rcases e with _ | _ | e
  · simp [S, PowerSeries.coeff_zero_mul_X]
  · simp [S, Finset.sum_range_succ, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X]; ring
  · rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ite_eq_right_iff.mpr (by omega)]
    linear_combination hrec e

/-- Prime-power match: `heckeCoeff n (p ^ e) = ((congruentCurve n).LFunction (p ^ e) : ℂ)`. -/
theorem heckeCoeff_eq_LFunction_prime_pow {n p : ℕ} (hn : Squarefree n) (hn0 : 0 < n)
    (hp : p.Prime) (e : ℕ) :
    heckeCoeff n (p ^ e) = ((congruentCurve n).LFunction (p ^ e) : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  set v₀ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  have hv₀_gen : Rat.HeightOneSpectrum.natGenerator v₀ = p :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)
  rw [LFunction_prime_pow n hp e]
  set P : ℤ[X] := ((congruentCurve n).baseChange (v₀.adicCompletion ℚ)).localPolynomial
    (v₀.adicCompletionIntegers ℚ)
  set Q : PowerSeries ℤ := ((congruentCurve n).baseChange (v₀.adicCompletion ℚ)).localPowerSeries
    (v₀.adicCompletionIntegers ℚ)
  set F : PowerSeries ℂ := PowerSeries.mk (fun k => heckeCoeff n (p ^ k))
  set φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hPQ : PowerSeries.map φ (P : PowerSeries ℤ) * PowerSeries.map φ Q = 1 := by
    rw [← map_mul]
    have h1 : (P : PowerSeries ℤ) * Q = 1 :=
      PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 (localPolynomial_constantCoeff v₀ n)
    rw [h1, map_one]
  -- Evaluate P using LocalReduction
  have hP_eval := localPolynomial_congruentCurve hn hn0 v₀
  dsimp only at hP_eval
  have hPF : PowerSeries.map φ (P : PowerSeries ℤ) * F = 1 := by
    by_cases hbad : p ∣ 2 * n
    · have hP1 : P = 1 := by
        rw [show P = _ from hP_eval, hv₀_gen]
        exact ite_eq_left_iff.mpr (fun h => False.elim (h hbad))
      have hF1 : F = 1 := by
        ext k; simp only [F, PowerSeries.coeff_mk, PowerSeries.coeff_one]
        rcases k with _ | k
        · simp [heckeCoeff_one]
        · simp [heckeCoeff_prime_pow_dvd hn0 hp hbad (k + 1) (by omega)]
      rw [hP1, Polynomial.coe_one, map_one, hF1, mul_one]
    · have hp2 : p ≠ 2 := fun h => hbad (h ▸ dvd_mul_right 2 n)
      have hpn : ¬ (p ∣ n) := fun h => hbad (dvd_mul_of_dvd_right h 2)
      have hPgood : P = 1 - C ((p : ℤ) + 1 - (Nat.card (congruentCurveMod n p).Point : ℤ)) * X +
          C (p : ℤ) * X ^ 2 := by
        have h1 : P = if Rat.HeightOneSpectrum.natGenerator v₀ ∣ 2 * n then 1
          else 1 - C ((Rat.HeightOneSpectrum.natGenerator v₀ : ℤ) + 1 -
            (Nat.card (congruentCurveMod n (Rat.HeightOneSpectrum.natGenerator v₀)).Point : ℤ)) * X +
            C (Rat.HeightOneSpectrum.natGenerator v₀ : ℤ) * X ^ 2 := hP_eval
        have h2 : ¬ (Rat.HeightOneSpectrum.natGenerator v₀ ∣ 2 * n) := by rwa [hv₀_gen]
        rw [h1, ite_eq_right_iff.mpr (fun h => False.elim (h2 h))]
        congr 1 <;> congr 1 <;> congr 1
        all_goals rw [hv₀_gen]
      have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
        have : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left hp2)
        omega
      rcases hp_mod4 with hp1 | hp3
      · -- p ≡ 1 (mod 4)
        obtain ⟨a, b, hab, ha2, hb2, hab4, hap⟩ := ap_congruentCurveMod_one_mod_four (n := n) hp1 hpn
        let ϖ : GaussianInt := ⟨a, b⟩
        have hϖP : IsPrimary ϖ := ⟨ha2, hb2, hab4⟩
        have hϖN : gNorm ϖ = p := by
          apply Nat.cast_injective (R := ℤ); rw [gNorm_intCast]; exact hab
        let α := psiN n ϖ
        let β := psiN n (star ϖ)
        have hchi := chiN_primary_one_mod_four hn hp1 hϖP hϖN
        have hchi_bar : chiN n (star ϖ).re (star ϖ).im = legC p (n : ZMod p) :=
          chiN_primary_one_mod_four hn hp1 (isPrimary_star hϖP) (by rw [gNorm_star, hϖN])
        have hαβ_sum : α + β = (((p : ℤ) + 1 - (Nat.card (congruentCurveMod n p).Point : ℤ)) : ℂ) := by
          rw [hap]
          unfold α β psiN; rw [hchi, hchi_bar]
          have : gToC ϖ + gToC (star ϖ) = 2 * (a : ℂ) := by
            unfold gToC ϖ; simp; ring
          rw [← mul_add, this]
        have hαβ_mul : α * β = (p : ℂ) := by
          unfold α β psiN; rw [hchi, hchi_bar]
          have hleg_sq : legC p (n : ZMod p) * legC p (n : ZMod p) = 1 :=
            legC_sq (by intro h0; exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h0))
          have hnormC : gToC ϖ * gToC (star ϖ) = (p : ℂ) := by
            have h1 : gToC ϖ * gToC (star ϖ) = ((a ^ 2 + b ^ 2 : ℤ) : ℂ) := by
              unfold gToC ϖ; simp; ring_nf; simp [Complex.I_sq]
            rw [h1, hab]; norm_cast
          calc legC p (n : ZMod p) * gToC ϖ * (legC p (n : ZMod p) * gToC (star ϖ))
              = (legC p (n : ZMod p) * legC p (n : ZMod p)) * (gToC ϖ * gToC (star ϖ)) := by ring
            _ = (p : ℂ) := by rw [hleg_sq, hnormC, one_mul]
        have hF_eq : F = PowerSeries.mk (fun k => ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)) := by
          ext k; simp only [F, PowerSeries.coeff_mk]
          exact heckeCoeff_prime_pow_one_mod_four hp hp1 hϖP hϖN k
        have hmap_nat : ∀ m : ℕ, PowerSeries.map φ (((m : ℤ[X]) : PowerSeries ℤ)) = (m : PowerSeries ℂ) := fun m => by
          change PowerSeries.map φ ((Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (m : ℤ[X])) = _
          rw [map_natCast, map_natCast]
        have hP_map : PowerSeries.map φ (P : PowerSeries ℤ) =
            1 - PowerSeries.C (α + β) * PowerSeries.X + PowerSeries.C (α * β) * PowerSeries.X ^ 2 := by
          rw [hPgood, hαβ_sum, hαβ_mul]
          simp [φ, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
            Polynomial.coe_X, Polynomial.coe_pow, hmap_nat]
        rw [hP_map, hF_eq]
        exact quadratic_euler_mul_eq_one α β
      · -- p ≡ 3 (mod 4): a_p = 0, P = 1 + p X^2
        have hap0 : (p : ℤ) + 1 - (Nat.card (congruentCurveMod n p).Point : ℤ) = 0 := by
          have := ap_congruentCurveMod_three_mod_four (n := n) hp3 hpn
          exact Int.cast_injective (α := ℂ) (by simpa using this)
        have hmap_nat : ∀ m : ℕ, PowerSeries.map φ (((m : ℤ[X]) : PowerSeries ℤ)) = (m : PowerSeries ℂ) := fun m => by
          change PowerSeries.map φ ((Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (m : ℤ[X])) = _
          rw [map_natCast, map_natCast]
        have hP_map : PowerSeries.map φ (P : PowerSeries ℤ) =
            1 + PowerSeries.C (p : ℂ) * PowerSeries.X ^ 2 := by
          rw [hPgood, hap0]
          simp [φ, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_pow, hmap_nat]
        rw [hP_map]
        have hexpand : (1 + PowerSeries.C (p : ℂ) * PowerSeries.X ^ 2) * F =
            F + PowerSeries.C (p : ℂ) * (F * PowerSeries.X * PowerSeries.X) := by ring
        rw [hexpand]
        ext k
        simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, F]
        rcases k with _ | _ | k
        · simp [heckeCoeff_one, PowerSeries.coeff_zero_mul_X]
        · have h1 := (heckeCoeff_prime_pow_three_mod_four (n := n) hp hp3 hpn 0).2
          simp only [mul_zero, zero_add, pow_one] at h1
          rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X]
          simp [h1]
        · rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X,
            PowerSeries.coeff_mk, ite_eq_right_iff.mpr (by omega)]
          rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · rw [show r + r = 2 * r by omega, show 2 * r + 2 = 2 * (r + 1) by omega,
              (heckeCoeff_prime_pow_three_mod_four hp hp3 hpn (r + 1)).1,
              (heckeCoeff_prime_pow_three_mod_four hp hp3 hpn r).1, pow_succ]; ring
          · rw [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega,
              (heckeCoeff_prime_pow_three_mod_four hp hp3 hpn (r + 1)).2,
              (heckeCoeff_prime_pow_three_mod_four hp hp3 hpn r).2]; ring
  have hFQ : F = PowerSeries.map φ Q := by
    calc F = 1 * F := (one_mul F).symm
      _ = (PowerSeries.map φ Q * PowerSeries.map φ (P : PowerSeries ℤ)) * F := by
          rw [mul_comm (PowerSeries.map φ Q), hPQ]
      _ = PowerSeries.map φ Q * (PowerSeries.map φ (P : PowerSeries ℤ) * F) := mul_assoc _ _ _
      _ = PowerSeries.map φ Q := by rw [hPF, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff e) hFQ
  simpa [F, φ] using hcoeff

/-- **Global Euler-Factor Match:** for every squarefree `n > 0` and every `k : ℕ`,
`heckeCoeff n k = ((congruentCurve n).LFunction k : ℂ)`. -/
theorem heckeCoeff_eq_LFunction {n : ℕ} (hn : Squarefree n) (hn0 : 0 < n) (k : ℕ) :
    heckeCoeff n k = ((congruentCurve n).LFunction k : ℂ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [heckeCoeff_zero]
    · rw [heckeCoeff_one, (LFunction_isMultiplicative n).map_one]; simp
    · set m := k + 2
      have hm2 : 2 ≤ m := by omega
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have : Fact p.Prime := ⟨hp⟩
      set e := padicValNat p m
      have he1 : 1 ≤ e := one_le_padicValNat_of_dvd (by omega) hpm
      obtain ⟨r, hr⟩ := (pow_padicValNat_dvd (p := p) (n := m))
      have hpr : ¬ (p ∣ r) := by
        intro hd
        have h1 : p ^ (e + 1) ∣ m := by rw [hr, pow_succ]; exact mul_dvd_mul_left (p ^ e) hd
        have := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mp h1; omega
      have hcop : Nat.Coprime (p ^ e) r := (hp.coprime_iff_not_dvd.mpr hpr).pow_left e
      have hr_lt : r < m := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr; omega
        calc r = 1 * r := (one_mul r).symm
          _ < p ^ e * r := Nat.mul_lt_mul_of_pos_right hpe_gt1 hr_pos
          _ = m := hr.symm
      rw [hr, heckeCoeff_mul_coprime n hcop, (LFunction_isMultiplicative n).map_mul_of_coprime hcop,
        Int.cast_mul, heckeCoeff_eq_LFunction_prime_pow hn hn0 hp e, ih r hr_lt]

end CongruentNumbers
