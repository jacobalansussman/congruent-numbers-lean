import CongruentNumbers.QuarticPointCount

/-!
# Phase 2E (Part 2) — Jacobi Sum Norm & Congruence mod `(2 + 2i)` for `p ≡ 1 (mod 4)`

Completes Gauss's biquadratic point-count theorem:
  `ap_congruentCurveMod_one_mod_four`: for prime `p ≡ 1 (mod 4)` with `p ∤ n`, there exists a
  primary Gaussian prime `a + bi` (`a² + b² = p`, `a % 2 = 1`, `b % 2 = 0`, `(a + b) % 4 = 1`)
  such that `p + 1 - #E_n(𝔽_p) = (n / p) * (2 * a)`.
-/

namespace CongruentNumbers

open Complex Real

/-- For any nontrivial multiplicative character `χ : ZMod p → ℂ`, `∑ x, χ x = 0`. -/
lemma sum_char_eq_zero {p : ℕ} [Fact p.Prime] (χ : ZMod p → ℂ)
    (_h0 : χ 0 = 0) (hmul : ∀ x y, χ (x * y) = χ x * χ y)
    (hne1 : ∃ a : ZMod p, a ≠ 0 ∧ χ a ≠ 1) :
    ∑ x : ZMod p, χ x = 0 := by
  obtain ⟨a, ha0, ha1⟩ := hne1
  have hshift : χ a * ∑ x : ZMod p, χ x = ∑ x : ZMod p, χ x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha0) _ _ fun x => ?_
    simp only [Equiv.mulLeft₀_apply, hmul]
  have hsub : (χ a - 1) * ∑ x : ZMod p, χ x = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha1)

/-- Gauss-sum factorization of the Jacobi sum: `G(χ) * G(ψ) = J(χ, ψ) * G(χ * ψ)`
whenever `ψ(-1) = 1` and `∑ (χ * ψ) = 0`. -/
lemma gaussSum_mul_eq_jacobi {p : ℕ} [Fact p.Prime] (χ ψ : ZMod p → ℂ)
    (hχ0 : χ 0 = 0) (_hψ0 : ψ 0 = 0)
    (hχmul : ∀ x y, χ (x * y) = χ x * χ y) (hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y)
    (hψneg1 : ψ (-1) = 1) (hsum_prod : ∑ x : ZMod p, χ x * ψ x = 0) :
    (∑ x : ZMod p, χ x * eZMod x) * (∑ y : ZMod p, ψ y * eZMod y) =
      (∑ u : ZMod p, χ u * ψ (u - 1)) * (∑ s : ZMod p, (χ s * ψ s) * eZMod s) := by
  have h1 : (∑ x : ZMod p, χ x * eZMod x) * (∑ y : ZMod p, ψ y * eZMod y) =
      ∑ s : ZMod p, (∑ x : ZMod p, χ x * ψ (s - x)) * eZMod s := by
    rw [Finset.sum_mul]
    calc ∑ x : ZMod p, χ x * eZMod x * ∑ y : ZMod p, ψ y * eZMod y
        = ∑ x : ZMod p, ∑ y : ZMod p, χ x * ψ y * eZMod (x + y) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by rw [eZMod_add]; ring
      _ = ∑ x : ZMod p, ∑ s : ZMod p, χ x * ψ (s - x) * eZMod s := by
            refine Finset.sum_congr rfl fun x _ => ?_
            refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
            simp only [Equiv.coe_addLeft, add_sub_cancel_left]
      _ = ∑ s : ZMod p, (∑ x : ZMod p, χ x * ψ (s - x)) * eZMod s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul ..).symm
  rw [h1]
  have hs0 : (∑ x : ZMod p, χ x * ψ (0 - x)) * eZMod (0 : ZMod p) = 0 := by
    have : ∑ x : ZMod p, χ x * ψ (0 - x) = 0 := by
      calc ∑ x : ZMod p, χ x * ψ (0 - x)
          = ∑ x : ZMod p, χ x * ψ ((-1) * x) := Finset.sum_congr rfl fun x _ => by ring_nf
        _ = ∑ x : ZMod p, χ x * ψ x := Finset.sum_congr rfl fun x _ => by rw [hψmul, hψneg1, one_mul]
        _ = 0 := hsum_prod
    rw [this, zero_mul]
  have hinner : ∀ s : ZMod p, s ≠ 0 →
      (∑ x : ZMod p, χ x * ψ (s - x)) * eZMod s =
      (∑ u : ZMod p, χ u * ψ (u - 1)) * ((χ s * ψ s) * eZMod s) := by
    intro s hs
    have hsub : ∑ x : ZMod p, χ x * ψ (s - x) = (χ s * ψ s) * ∑ u : ZMod p, χ u * ψ (u - 1) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft₀ s hs) _ _ fun u => ?_).symm
      simp only [Equiv.mulLeft₀_apply]
      have hdiff : s - s * u = (-1 : ZMod p) * s * (u - 1) := by ring
      rw [hχmul, hdiff, hψmul, hψmul, hψneg1, one_mul]; ring
    rw [hsub]; ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = 0
  · subst hs; rw [hs0, hχ0, zero_mul, zero_mul, mul_zero]
  · exact hinner s hs

/-- **Gauss's Biquadratic Point-Count Theorem for `p ≡ 1 (mod 4)`:**
There exists a primary Gaussian prime `a + bi` (`a² + b² = p`, `a % 2 = 1`, `b % 2 = 0`,
`(a + b) % 4 = 1`) such that `p + 1 - #E_n(𝔽_p) = (n / p) * (2 * a)`. -/
theorem ap_congruentCurveMod_one_mod_four {n p : ℕ} [Fact p.Prime]
    (hp1 : p % 4 = 1) (hpn : ¬ (p ∣ n)) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ) ∧
      a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1 ∧
      ((p : ℤ) + 1 - (Nat.card (congruentCurveMod n p).Point : ℤ) : ℂ) =
        legC p (n : ZMod p) * (2 * (a : ℂ)) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legC p (-1) = 1 := by
    rw [show (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) by norm_num, legC_intCast,
      legendreSym.at_neg_one hp2]
    have hχ4 : ZMod.χ₄ (p : ZMod 4) = 1 := by
      have hcast : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
        conv_lhs => rw [← Nat.mod_add_div p 4]
        push_cast
        simp [show (4 : ZMod 4) = 0 by decide]
      rw [hcast, hp1]; decide
    rw [hχ4]; norm_num
  obtain ⟨χ, hχ0, hχmul, hχsq, hχstar, ⟨g₀, hg₀⟩⟩ := exists_quartic_char (p := p) hp1
  let χC : ZMod p → ℂ := fun x => gToC (χ x)
  have hχC0 : χC 0 = 0 := by simp [χC, hχ0, gToC_zero]
  have hχCmul : ∀ x y, χC (x * y) = χC x * χC y := fun x y => by simp [χC, hχmul, gToC_mul]
  have hχCstar : ∀ x, x ≠ 0 → χC x * star (χC x) = 1 := fun x hx => by
    simp [χC, gToC_star, ← gToC_mul, hχstar x hx, gToC_one]
  have hχCsq : ∀ x, χC x * χC x = legC p x := fun x => by
    have h := congrArg gToC (hχsq x)
    rw [sq, gToC_mul, gToC_intCast] at h
    exact h
  have hg₀_ne0 : g₀ ≠ 0 := by
    intro h; rw [h, hχ0] at hg₀
    have := congrArg Zsqrtd.im hg₀; norm_num at this
  have hχC_sum : ∑ x : ZMod p, χC x = 0 := by
    refine sum_char_eq_zero χC hχC0 hχCmul ⟨g₀, hg₀_ne0, ?_⟩
    intro h1
    have := congrArg Complex.im h1
    simp [χC, hg₀, gToC] at this
  have hχC3_sum : ∑ x : ZMod p, χC x * legC p x = 0 := by
    refine sum_char_eq_zero (fun x => χC x * legC p x) (by simp [hχC0])
      (fun x y => by rw [hχCmul, legC_mul]; ring) ⟨g₀, hg₀_ne0, ?_⟩
    intro h1
    have hleg_g0 : legC p g₀ = -1 := by
      rw [← hχCsq g₀]
      simp [χC, hg₀, gToC]
    rw [hleg_g0] at h1
    have := congrArg Complex.im h1
    simp [χC, hg₀, gToC] at this
  -- Define Jacobi sum J ∈ ℤ[i]
  let J : GaussianInt := ∑ u : ZMod p, χ u * (quadraticChar (ZMod p) (u - 1) : GaussianInt)
  have hJC : gToC J = ∑ u : ZMod p, χC u * legC p (u - 1) := by
    unfold J
    have hsum : ∀ (S : Finset (ZMod p)) (f : ZMod p → GaussianInt),
        gToC (∑ u ∈ S, f u) = ∑ u ∈ S, gToC (f u) := fun S f => by
      induction S using Finset.cons_induction with
      | empty => simp [gToC_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, gToC_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun u _ => by rw [gToC_mul, gToC_intCast]; rfl
  -- Step 1: |J|² = p via Gauss sums
  have hJnorm : J.re ^ 2 + J.im ^ 2 = (p : ℤ) := by
    have hfac := gaussSum_mul_eq_jacobi χC (legC p) hχC0 legC_zero hχCmul legC_mul hneg1 hχC3_sum
    have hN1 := gaussSum_char_normSq χC hχC0 hχCmul hχCstar hχC_sum
    have hN2 := gaussSum_char_normSq (legC p) legC_zero legC_mul (fun x hx => by
      have hreal : star (legC p x) = legC p x := by unfold legC; simp
      rw [hreal, legC_sq hx]) (sum_legC_eq_zero hp2)
    have hN3 := gaussSum_char_normSq (fun x => χC x * legC p x) (by simp [hχC0])
      (fun x y => by rw [hχCmul, legC_mul]; ring)
      (fun x hx => by
        have hreal : star (legC p x) = legC p x := by unfold legC; simp
        rw [star_mul', hreal]
        calc χC x * legC p x * (star (χC x) * legC p x)
            = (χC x * star (χC x)) * (legC p x * legC p x) := by ring
          _ = 1 := by rw [hχCstar x hx, legC_sq hx, mul_one])
      hχC3_sum
    have hmul_star : gToC J * star (gToC J) * (p : ℂ) = (p : ℂ) * (p : ℂ) := by
      rw [← hJC] at hfac
      calc gToC J * star (gToC J) * (p : ℂ)
          = (gToC J * ∑ s : ZMod p, (χC s * legC p s) * eZMod s) *
              star (gToC J * ∑ s : ZMod p, (χC s * legC p s) * eZMod s) := by
                rw [← hN3, star_mul']; ring
        _ = ((∑ x : ZMod p, χC x * eZMod x) * (∑ y : ZMod p, legC p y * eZMod y)) *
              star ((∑ x : ZMod p, χC x * eZMod x) * (∑ y : ZMod p, legC p y * eZMod y)) := by
                rw [hfac]
        _ = ((∑ x : ZMod p, χC x * eZMod x) * star (∑ x : ZMod p, χC x * eZMod x)) *
              ((∑ y : ZMod p, legC p y * eZMod y) * star (∑ y : ZMod p, legC p y * eZMod y)) := by
                rw [star_mul']; ring
        _ = (p : ℂ) * (p : ℂ) := by rw [hN1, hN2]
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hJsq : gToC J * star (gToC J) = (p : ℂ) := mul_right_cancel₀ hpC hmul_star
    rw [gToC_mul_star] at hJsq
    exact Int.cast_injective (α := ℂ) (by simpa using hJsq)
  -- Step 2: ∑ t, legC p (t³ - t) = 2 * J.re
  have hsum_E1 : ∑ t : ZMod p, legC p (t ^ 3 - t) = 2 * (J.re : ℂ) := by
    have h2J : gToC J + star (gToC J) = 2 * (J.re : ℂ) := by
      simp [gToC]; ring
    rw [← h2J, hJC, star_sum, ← Finset.sum_add_distrib]
    have hstar_term : ∀ u : ZMod p,
        χC u * legC p (u - 1) + star (χC u * legC p (u - 1)) =
        (χC u + star (χC u)) * legC p (u - 1) := fun u => by
      have hreal : star (legC p (u - 1)) = legC p (u - 1) := by unfold legC; simp
      rw [star_mul', hreal]; ring
    simp_rw [hstar_term]
    -- Fiberwise over u = t²
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ZMod p => t ^ 2) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      have hf : Finset.univ.filter (fun t : ZMod p => t ^ 2 = 0) = {0} := by ext t; simp
      rw [hf, Finset.sum_singleton]; simp [legC_zero, hχC0]
    · by_cases hsq : IsSquare u
      · obtain ⟨r, hr⟩ := hsq
        have hr0 : r ≠ 0 := fun h => hu (by rw [hr, h, mul_zero])
        have h2ne : (2 : ZMod p) ≠ 0 := fun h => by
          have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
          have := hp.two_le; omega
        have hne : r ≠ -r := fun h => h2ne ((mul_eq_zero.mp (show (2 : ZMod p) * r = 0 by linear_combination h)).resolve_right hr0)
        have hf : Finset.univ.filter (fun t : ZMod p => t ^ 2 = u) = {r, -r} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hr, sq]
          constructor
          · intro h
            rcases mul_eq_zero.mp (show (t - r) * (t + r) = 0 by linear_combination h) with h1 | h2
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
          · rintro (rfl | rfl) <;> ring
        have hχu : χC u = legC p r := by rw [hr, hχCmul, hχCsq]
        have hreal : star (legC p r) = legC p r := by unfold legC; simp
        rw [hf, Finset.sum_pair hne, hχu, hreal]
        have h1 : r ^ 3 - r = r * (u - 1) := by rw [hr]; ring
        have h2 : (-r) ^ 3 - -r = (-1 : ZMod p) * r * (u - 1) := by rw [hr]; ring
        rw [h1, h2, legC_mul, legC_mul, legC_mul, hneg1, one_mul]; ring
      · have hf : Finset.univ.filter (fun t : ZMod p => t ^ 2 = u) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact hsq ⟨t, by rw [← h, sq]⟩
        rw [hf, Finset.sum_empty]
        have hlegu : legC p u = -1 := by unfold legC; simp [quadraticChar_apply, quadraticCharFun, hu, hsq]
        have hχ_sq : χC u * χC u = -1 := (hχCsq u).trans hlegu
        have hχ_add : χC u + star (χC u) = 0 := by
          have h1 := hχCstar u hu
          have h2 : χC u * (χC u + star (χC u)) = 0 := by rw [mul_add, hχ_sq, h1]; ring
          have hne0 : χC u ≠ 0 := fun hz => by rw [hz, zero_mul] at h1; exact zero_ne_one h1
          exact (mul_eq_zero.mp h2).resolve_left hne0
        rw [hχ_add, zero_mul]
  -- Step 3: -J ≡ 1 (mod 2 + 2i), i.e., (-J.re) % 2 = 1 ∧ (-J.im) % 2 = 0 ∧ (-J.re + -J.im) % 4 = 1
  have hmod : (-J.re) % 2 = 1 ∧ (-J.im) % 2 = 0 ∧ ((-J.re) + (-J.im)) % 4 = 1 := by
    let S := (Finset.univ.erase (0 : ZMod p)).erase 1
    have hJ_S : J = ∑ u ∈ S, χ u * (quadraticChar (ZMod p) (u - 1) : GaussianInt) := by
      unfold J
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hχ0, zero_mul, zero_add]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)]
      rw [sub_self, MulChar.map_zero, Int.cast_zero, mul_zero, zero_add]
    have hχ_sumG : ∑ u : ZMod p, χ u = 0 := by
      have h0 : gToC (∑ u : ZMod p, χ u) = 0 := by
        have hsum : ∀ (T : Finset (ZMod p)), gToC (∑ u ∈ T, χ u) = ∑ u ∈ T, χC u := fun T => by
          induction T using Finset.cons_induction with
          | empty => simp [gToC_zero]
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, gToC_add, ih]
        rw [hsum, hχC_sum]
      ext
      · have h1 := congrArg Complex.re h0
        simp only [gToC, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.intCast_im, mul_zero, Complex.zero_re] at h1
        change (∑ u : ZMod p, χ u).re = 0
        exact Int.cast_injective (α := ℝ) (by simp only [Int.cast_zero]; linarith)
      · have h1 := congrArg Complex.im h0
        simp only [gToC, Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.intCast_re, mul_one, mul_zero, add_zero, zero_add,
          Complex.zero_im] at h1
        change (∑ u : ZMod p, χ u).im = 0
        exact Int.cast_injective (α := ℝ) (by simp only [Int.cast_zero]; linarith)
    have hχ_S : ∑ u ∈ S, χ u = -1 := by
      have h1 := hχ_sumG
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hχ0, zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)] at h1
      have hχ1 : χ 1 = 1 := by
        have hm := hχmul 1 1; rw [mul_one] at hm
        have hst := hχstar 1 one_ne_zero
        have hne : χ 1 ≠ 0 := fun hz => by rw [hz, zero_mul] at hst; exact zero_ne_one hst
        exact (mul_left_cancel₀ hne (by rw [← hm, mul_one])).symm
      rw [hχ1] at h1
      linear_combination h1
    have hψ_S : ∑ u ∈ S, (quadraticChar (ZMod p) (u - 1) : GaussianInt) = -1 := by
      have hsumZ : ∑ u : ZMod p, quadraticChar (ZMod p) (u - 1) = 0 := by
        have h1 : ∑ u : ZMod p, quadraticChar (ZMod p) (u - 1) = ∑ v : ZMod p, quadraticChar (ZMod p) v :=
          Fintype.sum_equiv (Equiv.subRight (1 : ZMod p)) _ _ fun _ => rfl
        rw [h1]
        have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
        exact MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one hrc)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)] at hsumZ
      have hqneg1 : quadraticChar (ZMod p) (0 - 1) = 1 := by
        rw [zero_sub]
        have := hneg1; unfold legC at this; exact_mod_cast this
      rw [hqneg1, sub_self, MulChar.map_zero, zero_add] at hsumZ
      have hSZ : ∑ u ∈ S, quadraticChar (ZMod p) (u - 1) = -1 := by linarith
      have : (∑ u ∈ S, (quadraticChar (ZMod p) (u - 1) : GaussianInt)) =
          ((∑ u ∈ S, quadraticChar (ZMod p) (u - 1) : ℤ) : GaussianInt) := by push_cast; rfl
      rw [this, hSZ]; simp
    have hScard : (S.card : GaussianInt) = (p : GaussianInt) - 2 := by
      have h1 : S.card = p - 2 := by
        dsimp only [S]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
        omega
      rw [h1]; have := hp.two_le; push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; ring
    -- Key identity: J + p = ∑_{u ∈ S} (χ u - 1) * (ψ(u - 1) - 1)
    let D : GaussianInt := ∑ u ∈ S, (χ u - 1) * ((quadraticChar (ZMod p) (u - 1) : GaussianInt) - 1)
    have hJp : J + (p : GaussianInt) = D := by
      have hD : D = J - (∑ u ∈ S, χ u) - (∑ u ∈ S, (quadraticChar (ZMod p) (u - 1) : GaussianInt)) + (S.card : GaussianInt) := by
        unfold D; rw [hJ_S]
        have hexp : ∀ u : ZMod p,
            (χ u - 1) * ((quadraticChar (ZMod p) (u - 1) : GaussianInt) - 1) =
            χ u * (quadraticChar (ZMod p) (u - 1) : GaussianInt) - χ u - (quadraticChar (ZMod p) (u - 1) : GaussianInt) + 1 :=
          fun u => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hD, hχ_S, hψ_S, hScard]; ring
    -- Every term in D is a multiple of (2 + 2i), i.e., re % 2 = 0 ∧ im % 2 = 0 ∧ (re + im) % 4 = 0!
    have hD_mod : D.re % 2 = 0 ∧ D.im % 2 = 0 ∧ (D.re + D.im) % 4 = 0 := by
      have hterm : ∀ u ∈ S,
          let z := (χ u - 1) * ((quadraticChar (ZMod p) (u - 1) : GaussianInt) - 1)
          z.re % 2 = 0 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 0 := by
        intro u hu
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hu).1
        -- χ u ∈ {1, -1, i, -i} since χ u * star (χ u) = 1
        have hst := hχstar u hu0
        have hnorm1 : (χ u).re ^ 2 + (χ u).im ^ 2 = 1 := by
          have := congrArg Zsqrtd.re hst
          simp [Zsqrtd.re_mul] at this; linarith
        have hχ_cases : χ u = ⟨1, 0⟩ ∨ χ u = ⟨-1, 0⟩ ∨ χ u = ⟨0, 1⟩ ∨ χ u = ⟨0, -1⟩ := by
          have hre_bd : (χ u).re = -1 ∨ (χ u).re = 0 ∨ (χ u).re = 1 := by
            have : (χ u).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (χ u).im]
            have hlo : -1 ≤ (χ u).re := by nlinarith
            have hhi : (χ u).re ≤ 1 := by nlinarith
            omega
          have him_bd : (χ u).im = -1 ∨ (χ u).im = 0 ∨ (χ u).im = 1 := by
            have : (χ u).im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (χ u).re]
            have hlo : -1 ≤ (χ u).im := by nlinarith
            have hhi : (χ u).im ≤ 1 := by nlinarith
            omega
          rcases hre_bd with h1 | h1 | h1 <;> rcases him_bd with h2 | h2 | h2
          · rw [h1, h2] at hnorm1; norm_num at hnorm1
          · right; left; ext <;> assumption
          · rw [h1, h2] at hnorm1; norm_num at hnorm1
          · right; right; right; ext <;> assumption
          · rw [h1, h2] at hnorm1; norm_num at hnorm1
          · right; right; left; ext <;> assumption
          · rw [h1, h2] at hnorm1; norm_num at hnorm1
          · left; ext <;> assumption
          · rw [h1, h2] at hnorm1; norm_num at hnorm1
        have hψ_cases : quadraticChar (ZMod p) (u - 1) = 1 ∨ quadraticChar (ZMod p) (u - 1) = -1 := by
          have hsq := quadraticChar_sq_one hu1
          have : (quadraticChar (ZMod p) (u - 1) - 1) * (quadraticChar (ZMod p) (u - 1) + 1) = 0 := by
            linear_combination hsq
          rcases mul_eq_zero.mp this with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
        rcases hχ_cases with hχv | hχv | hχv | hχv <;> rcases hψ_cases with hψv | hψv <;>
          · simp only [hχv, hψv]; decide
      -- Sum preserves (re % 2 = 0 ∧ im % 2 = 0 ∧ (re + im) % 4 = 0)
      suffices ∀ T : Finset (ZMod p),
          (∀ u ∈ T, let z := (χ u - 1) * ((quadraticChar (ZMod p) (u - 1) : GaussianInt) - 1)
            z.re % 2 = 0 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 0) →
          let w := ∑ u ∈ T, (χ u - 1) * ((quadraticChar (ZMod p) (u - 1) : GaussianInt) - 1)
          w.re % 2 = 0 ∧ w.im % 2 = 0 ∧ (w.re + w.im) % 4 = 0 from this S hterm
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hT
        have ha' := hT a (Finset.mem_cons_self a s)
        have hs' := ih (fun u hu => hT u (Finset.mem_cons_of_mem hu))
        dsimp only at ha' hs' ⊢
        rw [Finset.sum_cons, Zsqrtd.re_add, Zsqrtd.im_add]
        omega
    have hre_eq : J.re + (p : ℤ) = D.re := by
      have := congrArg Zsqrtd.re hJp; simpa using this
    have him_eq : J.im = D.im := by
      have := congrArg Zsqrtd.im hJp; simpa using this
    omega
  -- Assemble π = -J = (-J.re, -J.im)!
  refine ⟨-J.re, -J.im, by nlinarith [hJnorm], hmod.1, hmod.2.1, hmod.2.2, ?_⟩
  have hcard := card_congruentCurveMod_eq (n := n) (p := p) hp2 hpn
  rw [sum_legC_congruentCurve_twist hpn, hsum_E1] at hcard
  push_cast at hcard ⊢
  linear_combination -hcard

end CongruentNumbers
