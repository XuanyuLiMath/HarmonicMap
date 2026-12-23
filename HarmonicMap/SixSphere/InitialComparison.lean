module

public import HarmonicMap.SixSphere.InitialSlots
public import Mathlib.Tactic.IntervalCases

/-!
# II.1.3: the polynomial inequalities of the two comparisons

`main.tex` lines 1064–1200, with `r = 4/3 + x`. For `k = 7` the first comparison covers `μ ≥ 1/20`
and the second one `μ ≤ 1/20`; for `8 ≤ k ≤ 13` the second one is enough, and larger `k` are
excluded by `γ ≥ 0`.
-/

@[expose] public section

namespace HarmonicMap

/-- The three roots of `F₀` (`main.tex` lines 1088–1106) for `r = 4/3 + x`, `0 ≤ x ≤ 17/12`, from
below by one linear function, together with the order of the three slots. -/
theorem root_sum_ge {x p q t : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 17 / 12)
    (hp : p = 0.2943 * (22 / 3 + x)) (ht : t = 35 / 6 - 7 / 8 * x)
    (hq : q = min (0.55 * (22 / 3 + x)) t) :
    q - p ≤ p ∧ t - q ≤ q - p ∧ 4.1796 - 0.939 * x ≤ √p + √(q - p) + √(t - q) := by
  have h1 : 1.469 + 0.09 * x ≤ √p := Real.le_sqrt_of_sq_le (by rw [hp]; nlinarith)
  rcases le_total (0.55 * (22 / 3 + x)) t with h | h
  · rw [min_eq_left h] at hq
    have h2 : 1.3693 + 0.036 * x ≤ √(q - p) :=
      Real.le_sqrt_of_sq_le (by rw [hp, hq]; nlinarith)
    have h3 : 1.3413 - 1.065 * x ≤ √(t - q) := by
      rcases le_total (1.3413 - 1.065 * x) 0 with h4 | h4
      · exact h4.trans (Real.sqrt_nonneg _)
      · exact Real.le_sqrt_of_sq_le (by rw [ht, hq]; nlinarith)
    refine ⟨by rw [hp, hq]; linarith, by rw [hp, hq, ht]; linarith, by linarith⟩
  · rw [min_eq_right h] at hq
    have h2 : 1.3693 + 0.036 * x ≤ √(q - p) :=
      Real.le_sqrt_of_sq_le (by rw [hp, hq, ht]; nlinarith)
    rw [ht] at h
    have h3 := Real.sqrt_nonneg (t - q)
    refine ⟨by rw [hp, hq, ht]; linarith, by rw [hp, hq, ht]; linarith, by linarith⟩

/-- The right side of the second comparison: `3 α + η t₀ + a n + (5 + j) μ + κ γ` for `n = 22/3 + x`
and a bound `a n` of `∑ w_i G_i`. -/
noncomputable def secondBracket (j x μ a : ℝ) : ℝ :=
  3 * ((5.5 + 0.75 * j) * (1 + μ) + (9 + 3 * j) / 35.75 * (13 / 12 + x))
    + (1 + 2 * j / 7 - 47 / 28 * ((9 + 3 * j) / 35.75)) * (35 / 6 - 7 / 8 * x)
    + a * (22 / 3 + x) + (5 + j) * μ
    + (9 + 3 * j) / 35.75 * (13.5 + j / 4 - (4 + j) * (4 / 3 + x))

/-- The second comparison for `k = 7` and `μ ≤ 1/20` (`main.tex` lines 1185–1200). -/
theorem second_comparison_seven {x μ g : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 17 / 12) (hμ : 0 ≤ μ)
    (hμ1 : μ ≤ 1 / 20) (hg : g = 13.5 + 1 / 4 - (4 + 1) * (4 / 3 + x)
      + 6.25 * 7 * ((4 * 7 - 4) / (25 * 7 - 4)) * μ) :
    g * secondBracket 1 x μ 0.818
      < (4.1796 - 0.939 * x) ^ 2 * (((22.5 + 0.25 * 1) / 7) ^ 2 * (1 + μ) + (2 + 1) / 7 * g) := by
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / 20 - μ := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 1 / 20 := by linarith
  obtain rfl : μ = 1 / 20 - y := by linarith
  subst hg
  simp only [secondBracket]
  have h1 := mul_nonneg hx hy0
  have h2 := mul_nonneg hy0 (sub_nonneg.mpr hy1)
  have h3 := mul_nonneg hy0 (sub_nonneg.mpr hx1)
  have h4 := mul_nonneg h1 (sub_nonneg.mpr hx1)
  have h5 := mul_nonneg (mul_nonneg hx hx) (sub_nonneg.mpr hx1)
  have h6 := mul_nonneg hx hx
  have h7 := mul_nonneg h6 hy0
  nlinarith

/-- The first comparison for `k = 7` and `μ ≥ 1/20` (`main.tex` lines 1064–1130), with the
denominator cleared. -/
theorem first_comparison_seven {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 17 / 12) (hy : 0 ≤ y) :
    (22 / 3 + x) * (0.817 + 0.35 * y) * ((85 / 12 - 5 * x)
        * (1 + 0.33 * (22 / 3 + x) + 7 * (1 / 20 + y))
          - 43.75 * (6 - 0.33 * (22 / 3 + x)) * (1 / 20 + y))
      < 81 / 49 * (21 / 20 + y) * (4.1796 - 0.939 * x) ^ 2
        * (1 + 0.33 * (22 / 3 + x) + 7 * (1 / 20 + y)) := by
  have h1 := mul_nonneg hx hy
  have h2 := mul_nonneg hy hy
  have h3 := mul_nonneg hx hx
  have h4 := mul_nonneg h3 hx
  have h5 := mul_nonneg h3 hy
  have h6 := mul_nonneg h3 h2
  have h7 := mul_nonneg h2 (sub_nonneg.mpr hx1)
  have h8 := mul_nonneg h4 hy
  have h9 := mul_nonneg h1 hy
  nlinarith

/-- The bound for `∑ w_i G_i` in the second comparison, `k = 7`. -/
theorem weighted_mass_seven {A n μ : ℝ} (hn : 22 / 3 ≤ n) (hμ : μ ≤ 1 / 20)
    (h : (A - 3 / 7 * n) ^ 2 * ((63 + 18 * 1) / 81)
      ≤ 50 / 147 * ((355 / 72 + 25 / 27 * 1) * (n * (1 + μ)) - (21 + 11 * 1) / 81 * n ^ 2)) :
    A ≤ 0.818 * n := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 0 < n := by linarith
  have h2 : (0.818 - 3 / 7) * n < A - 3 / 7 * n := by linarith
  have h3 : ((0.818 - 3 / 7) * n) ^ 2 < (A - 3 / 7 * n) ^ 2 :=
    pow_lt_pow_left₀ h2 (by nlinarith) two_ne_zero
  nlinarith [mul_nonneg h1.le (sub_nonneg.mpr hμ), mul_nonneg h1.le (sub_nonneg.mpr hn)]

/-- The bound for `∑ w_i G_i` in the first comparison, `k = 7`. -/
theorem weighted_mass_seven' {A n y : ℝ} (hn : 22 / 3 ≤ n) (hy : 0 ≤ y)
    (h : (A - 3 / 7 * n) ^ 2 * ((63 + 18 * 1) / 81) ≤ 50 / 147 * ((355 / 72 + 25 / 27 * 1)
      * (n * (1 + (1 / 20 + y))) - (21 + 11 * 1) / 81 * n ^ 2)) :
    A ≤ (0.817 + 0.35 * y) * n := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 0 < n := by linarith
  have h2 : (0.817 + 0.35 * y - 3 / 7) * n < A - 3 / 7 * n := by linarith
  have h3 : ((0.817 + 0.35 * y - 3 / 7) * n) ^ 2 < (A - 3 / 7 * n) ^ 2 :=
    pow_lt_pow_left₀ h2 (by nlinarith) two_ne_zero
  nlinarith [mul_nonneg h1.le (sub_nonneg.mpr hn), mul_nonneg h1.le hy,
    mul_nonneg (mul_nonneg h1.le hy) (sub_nonneg.mpr hn), mul_nonneg (mul_nonneg h1.le h1.le)
      (mul_nonneg hy hy)]

/-- The bound for `∑ w_i G_i`, `k ≥ 8`. -/
theorem weighted_mass_ge_eight {A n μ j : ℝ} (hj : 2 ≤ j) (hn : 22 / 3 ≤ n)
    (hμ : μ ≤ 0.073 * (n - 6))
    (h : (A - 3 / 7 * n) ^ 2 * ((63 + 18 * j) / 81) ≤ 50 / 147 * ((355 / 72 + 25 / 27 * j)
      * (n * (1 + μ)) - (21 + 11 * j) / 81 * n ^ 2)) :
    A ≤ 0.833 * n := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 0 < n := by linarith
  have h2 : (0.833 - 3 / 7) * n < A - 3 / 7 * n := by linarith
  have h3 : ((0.833 - 3 / 7) * n) ^ 2 < (A - 3 / 7 * n) ^ 2 :=
    pow_lt_pow_left₀ h2 (by nlinarith) two_ne_zero
  have h4 := mul_le_mul_of_nonneg_right h3.le (by positivity : 0 ≤ (63 + 18 * j) / 81)
  have h5 : (355 / 72 + 25 / 27 * j) * (n * (1 + μ))
      ≤ (355 / 72 + 25 / 27 * j) * (n * (1 + 0.073 * (n - 6))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h1.le) (by positivity)
  have h6 : 0 < n * ((0.833 - 3 / 7) ^ 2 * n * ((63 + 18 * j) / 81)
      - 50 / 147 * ((355 / 72 + 25 / 27 * j) * (1 + 0.073 * (n - 6))
        - (21 + 11 * j) / 81 * n)) := by
    refine mul_pos h1 ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hn)]
  linarith

/-- The second comparison for `8 ≤ k ≤ 13` (`main.tex` lines 1185–1200). -/
theorem second_comparison_ge_eight {k : ℕ} (hk : 8 ≤ k) (hk1 : k ≤ 13) {j x μ g : ℝ}
    (hj : j = (k : ℝ) - 6) (hx : 0 ≤ x) (hx1 : x ≤ 17 / 12)
    (hγ : 0 ≤ 13.5 + j / 4 - (4 + j) * (4 / 3 + x)) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 0.073 * (4 / 3 + x))
    (hg : g = 13.5 + j / 4 - (4 + j) * (4 / 3 + x)
      + 6.25 * k * ((4 * k - 4) / (25 * k - 4)) * μ) :
    g * secondBracket j x μ 0.833
      < (4.1796 - 0.939 * x) ^ 2 * (((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g) := by
  obtain ⟨y, hy⟩ : ∃ y, y = 0.073 * (4 / 3 + x) - μ := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  obtain rfl : μ = 0.073 * (4 / 3 + x) - y := by linarith
  have h1 := mul_nonneg hx hy0
  have h2 := mul_nonneg hy0 hμ
  have h3 := mul_nonneg hy0 (sub_nonneg.mpr hx1)
  have h4 := mul_nonneg h1 (sub_nonneg.mpr hx1)
  have h6 := mul_nonneg hx hx
  have h5 := mul_nonneg h6 (sub_nonneg.mpr hx1)
  have h7 := mul_nonneg hy0 hγ
  have h8 := mul_nonneg h1 hμ
  subst hg
  simp only [secondBracket]
  interval_cases k <;> norm_num at hj <;> subst hj <;> norm_num at hγ h7 ⊢ <;> nlinarith

end HarmonicMap
