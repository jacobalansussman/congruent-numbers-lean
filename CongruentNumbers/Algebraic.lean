import CongruentNumbers.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# From positive finrank to a triangle

The discriminant is `64 * n^6`, nonzero for `n ≠ 0`.
For `0 < n` and rational coordinates on the curve with `y ≠ 0`, the sides are
`|x² - n²| / |y|`, `2n|x| / |y|` and `(x² + n²) / |y|`.

Positive finrank makes the group infinite, so a point with `y ≠ 0` exists.
`congruent_of_finrank_pos` combines these steps for `0 < n`.
-/

namespace CongruentNumbers

lemma congruentCurve_Δ (n : ℕ) : (congruentCurve n).Δ = 64 * (n : ℚ) ^ 6 := by
  simp [congruentCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma congruentCurve_isElliptic {n : ℕ} (hn : n ≠ 0) : (congruentCurve n).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, congruentCurve_Δ]
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 6 hn'))

lemma congruentCurve_equation_iff (n : ℕ) (x y : ℚ) :
    (congruentCurve n).Equation x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  simp [congruentCurve, WeierstrassCurve.Affine.equation_iff]
  ring_nf

/-- Explicit right triangle from any rational point `(x, y)` on `E_n` with `y ≠ 0`. -/
theorem congruent_of_point_y_ne_zero {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (heq : (congruentCurve n).Equation x y) (hy : y ≠ 0) :
    IsCongruentNumber n := by
  rw [congruentCurve_equation_iff] at heq
  have hfac : y ^ 2 = x * (x ^ 2 - (n : ℚ) ^ 2) := by linarith
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hx_ne : x ≠ 0 := by
    intro hx0; rw [hx0, zero_mul] at hfac; linarith
  have hx2_ne : x ^ 2 - (n : ℚ) ^ 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; linarith
  have hy_abs : 0 < |y| := abs_pos.mpr hy
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  refine ⟨|x ^ 2 - (n : ℚ) ^ 2| / |y|, 2 * (n : ℚ) * |x| / |y|, (x ^ 2 + (n : ℚ) ^ 2) / |y|,
    div_pos (abs_pos.mpr hx2_ne) hy_abs,
    div_pos (mul_pos (mul_pos (by norm_num) hn_pos) (abs_pos.mpr hx_ne)) hy_abs,
    div_pos (by positivity) hy_abs, ?_, ?_⟩
  · have h1 : |x ^ 2 - (n : ℚ) ^ 2| ^ 2 = (x ^ 2 - (n : ℚ) ^ 2) ^ 2 := sq_abs _
    have h2 : |x| ^ 2 = x ^ 2 := sq_abs _
    have h3 : |y| ^ 2 = y ^ 2 := sq_abs _
    field_simp [hy_abs.ne']
    nlinarith [h1, h2]
  · have habs : |x ^ 2 - (n : ℚ) ^ 2| * |x| = y ^ 2 := by
      rw [← abs_mul, mul_comm, ← hfac, abs_of_pos hy2]
    have h3 : |y| ^ 2 = y ^ 2 := sq_abs _
    field_simp [hy_abs.ne']
    nlinarith [habs, h3]

/-- Any `ℤ`-module with positive `Module.finrank` is infinite. -/
private lemma infinite_of_finrank_pos {M : Type*} [AddCommGroup M]
    (hr : 0 < Module.finrank ℤ M) : Infinite M := by
  by_contra hnotinf
  rw [not_infinite_iff_finite] at hnotinf
  have : Finite M := hnotinf
  have hrank0 : Module.rank ℤ M = 0 := by
    rw [Module.rank_def]
    refine le_antisymm (ciSup_le ?_) zero_le
    rintro ⟨s, hs⟩
    by_contra hne
    have hsne : s.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      apply hne
      simp [hempty]
    obtain ⟨p, hp⟩ := hsne
    have hfin : IsOfFinAddOrder p := isOfFinAddOrder_of_finite p
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
    obtain ⟨k, hkpos, hkp⟩ := hfin
    have hzero : (k : ℤ) • (⟨p, hp⟩ : s).1 = 0 := by simpa using hkp
    have hkz : (k : ℤ) = 0 :=
      linearIndependent_iff'.mp hs {⟨p, hp⟩} (fun _ => (k : ℤ))
        (by simpa using hzero) ⟨p, hp⟩ (by simp)
    omega
  have hfin0 : Module.finrank ℤ M = 0 := by rw [Module.finrank, hrank0, map_zero]
  omega

/-- There are at most 3 affine points with `y = 0` on `E_n`, so any `E_n(ℚ)` with
positive Mordell–Weil rank contains a point `(x, y)` with `y ≠ 0`. -/
theorem point_y_ne_zero_of_finrank_pos {n : ℕ} (hn : n ≠ 0)
    (hr : 0 < Module.finrank ℤ (congruentCurve n).Point) :
    ∃ x y : ℚ, (congruentCurve n).Equation x y ∧ y ≠ 0 := by
  classical
  have : (congruentCurve n).IsElliptic := congruentCurve_isElliptic hn
  have hinf : Infinite (congruentCurve n).Point := infinite_of_finrank_pos hr
  by_contra hall
  push Not at hall
  let S : Set (congruentCurve n).Point :=
    {0} ∪ Set.image (fun x : ({0, (n : ℚ), -(n : ℚ)} : Finset ℚ) =>
      if h : (congruentCurve n).Nonsingular x.1 0 then
        WeierstrassCurve.Affine.Point.some x.1 0 h
      else 0) Set.univ
  have hSfin : S.Finite := (Set.finite_singleton 0).union (Set.finite_univ.image _)
  have hcov : Set.univ ⊆ S := by
    intro P _
    cases P with
    | zero => exact Or.inl rfl
    | some x y hns =>
      have hy0 : y = 0 := hall x y hns.left
      subst hy0
      have heq := (congruentCurve_equation_iff n x 0).mp hns.left
      have hfac : x * (x - (n : ℚ)) * (x + (n : ℚ)) = 0 := by linarith
      have hxmem : x ∈ ({0, (n : ℚ), -(n : ℚ)} : Finset ℚ) := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · rcases mul_eq_zero.mp h1 with rfl | h1'
          · simp
          · simp [sub_eq_zero.mp h1']
        · simp [add_eq_zero_iff_eq_neg.mp h2]
      refine Or.inr ⟨⟨x, hxmem⟩, Set.mem_univ _, ?_⟩
      exact dite_eq_left_of_eq_true (eq_true hns)
  exact hinf.not_finite (Set.finite_univ_iff.mp (hSfin.subset hcov))

/-- Positive Mordell–Weil rank on `E_n` implies `n` is a congruent number. -/
theorem congruent_of_finrank_pos {n : ℕ} (hn : 0 < n)
    (hr : 0 < Module.finrank ℤ (congruentCurve n).Point) :
    IsCongruentNumber n := by
  obtain ⟨x, y, heq, hy⟩ := point_y_ne_zero_of_finrank_pos hn.ne' hr
  exact congruent_of_point_y_ne_zero hn heq hy

end CongruentNumbers
