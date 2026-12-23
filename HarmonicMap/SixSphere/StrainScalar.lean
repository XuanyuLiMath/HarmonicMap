module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The scalar inequalities of the strain estimate

`main.tex` lines 2788–2818: real numbers only. For `s_1, …, s_6 ≥ 0` with sum `1` and maximum `x`
put `D₀ = ∑ f(s_i) + (2/3) f(x)`, `f(y) = y / (c + y)`, `c = b / 2`, and
`A = 3a²/2 - a/2 + (∑ s_i²) / 4`. Then `D₀ A ≤ 1` for `(a, b) = (2/3, 5/9)` and `(7/15, 37/375)`.
The constants `κ, M` are those of the table at lines 2761–2767. In the statements
`D₀ = 4 (½ ∑ s_i / (b + 2 s_i) + ⅓ x / (b + 2x))`.

`strain_density_le` is the pointwise estimate of the regularized density, with an error `O(ε)`.
-/

@[expose] public section

namespace HarmonicMap

set_option linter.unusedVariables false in -- `hM` is not needed
/-- **`D₀ A ≤ 1` from one inequality on `[0, 1]`** (`main.tex` lines 2788–2818). `hκb` is the bound
for the tangent remainder of `f`, and `hpoly` the bound of `D₀ + 4 κ A` when the five smaller `s_i`
are equal. -/
theorem strain_scalar_le_one {a b κ M : ℝ} (hb : 0 < b) (hκ : 0 < κ)
    (hA : 0 ≤ 3 * a ^ 2 / 2 - a / 2)
    (hκb : 4 * κ * (1 + 3 * b) ^ 3 ≤ 675 * (b / 2)) (hM : 0 ≤ M) (hMκ : M ^ 2 ≤ 16 * κ)
    (hpoly : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      5 / 3 * (x / (b / 2 + x)) + 5 * (1 - x) / (1 + 5 * (b / 2) - x)
        + 4 * κ * (3 * a ^ 2 / 2 - a / 2 + (x ^ 2 + (1 - x) ^ 2 / 5) / 4) ≤ M)
    {s : Fin 6 → ℝ} (hs : ∀ i, 0 ≤ s i) (hsum : ∑ i, s i = 1) {x : ℝ} (hx : ∀ i, s i ≤ x)
    (hx' : ∃ i, s i = x) :
    4 * (1 / 2 * ∑ i, s i / (b + 2 * s i) + 1 / 3 * (x / (b + 2 * x)))
      * (3 * a ^ 2 / 2 - a / 2 + (∑ i, s i ^ 2) / 4) ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := hx'
  have hx0 : 0 ≤ x := hi₀ ▸ hs i₀
  have hx1 : x ≤ 1 := by
    rw [← hi₀, ← hsum]; exact Finset.single_le_sum (fun i _ => hs i) (Finset.mem_univ i₀)
  obtain ⟨c, hc⟩ : ∃ c, c = b / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hbc : b = 2 * c := by rw [hc]; ring
  -- the five other entries have mean `y`
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - x) / 5 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  have hxy : x = 1 - 5 * y := by rw [hy]; ring
  have hcy : 0 < c + y := by linarith
  -- `D₀ = ∑ f(s_i) + (2/3) f(x)` with `f(t) = t / (c + t)`
  have hhalf : ∀ t, t / (b + 2 * t) = 1 / 2 * (t / (c + t)) := fun t => by
    rw [hbc, ← mul_add, div_mul_eq_div_div_swap]; ring
  -- arithmetic and geometric means
  have hamgm : κ * ((c + y) ^ 2 * (c + x)) ≤ c := by
    have h1 : 675 * ((c + x) * (c + y) ^ 2) ≤ 4 * (1 + 3 * b) ^ 3 := by
      have e : 4 * (1 + 3 * b) ^ 3 - 675 * ((c + x) * (c + y) ^ 2)
          = 4 * ((c + x) - 5 / 2 * (c + y)) ^ 2 * ((c + x) + 20 * (c + y)) := by
        rw [hbc, hxy]; ring
      have h : 0 ≤ 4 * ((c + x) - 5 / 2 * (c + y)) ^ 2 * ((c + x) + 20 * (c + y)) := by
        have : 0 ≤ (c + x) + 20 * (c + y) := by linarith
        positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hκ.le
    rw [← hc] at hκb
    linarith
  -- the tangent of `f` at `y`, with its remainder
  have htan : ∀ t, 0 ≤ t → t ≤ x →
      t / (c + t) ≤ y / (c + y) + c / (c + y) ^ 2 * (t - y) - κ * (t - y) ^ 2 := fun t ht htx => by
    have hct : 0 < c + t := by linarith
    have e : t / (c + t) = y / (c + y) + c / (c + y) ^ 2 * (t - y)
        - c / ((c + y) ^ 2 * (c + t)) * (t - y) ^ 2 := by
      field_simp; ring
    have h : κ ≤ c / ((c + y) ^ 2 * (c + t)) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ hamgm
      gcongr
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (t - y))
    rw [e]; linarith
  -- sums over the other five entries
  set S := Finset.univ.erase i₀ with hS
  have hcard : (S.card : ℝ) = 5 := by simp [hS, Finset.card_erase_of_mem]
  have hsplit : ∀ F : ℝ → ℝ, ∑ i, F (s i) = F x + ∑ i ∈ S, F (s i) := fun F => by
    rw [← hi₀, hS, Finset.add_sum_erase _ (fun i => F (s i)) (Finset.mem_univ i₀)]
  have hS1 : ∑ i ∈ S, s i = 5 * y := by
    have := hsplit id; simp only [id] at this; rw [hsum] at this; rw [hy]; linarith
  have hSf : ∑ i ∈ S, s i / (c + s i)
      ≤ 5 * (y / (c + y)) - κ * (∑ i ∈ S, s i ^ 2 - 5 * y ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => htan (s i) (hs i) (hx i)).trans (le_of_eq ?_)
    have e : ∀ i, y / (c + y) + c / (c + y) ^ 2 * (s i - y) - κ * (s i - y) ^ 2
        = (y / (c + y) - c / (c + y) ^ 2 * y - κ * y ^ 2)
          + (c / (c + y) ^ 2 + 2 * κ * y) * s i - κ * s i ^ 2 := fun i => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, hcard, ← Finset.mul_sum, hS1]
    ring
  -- `D₀ + 4 κ A ≤ M`
  set A := 3 * a ^ 2 / 2 - a / 2 + (∑ i, s i ^ 2) / 4 with hAdef
  set D₀ := ∑ i, s i / (c + s i) + 2 / 3 * (x / (c + x)) with hD₀
  have hA0 : 0 ≤ A := by
    have : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hAdef]; linarith
  have hD0 : 0 ≤ D₀ := by
    have h1 : 0 ≤ ∑ i, s i / (c + s i) := Finset.sum_nonneg fun i _ => by
      have := hs i; positivity
    have h2 : 0 ≤ x / (c + x) := by positivity
    rw [hD₀]; linarith
  have hbound : D₀ + 4 * κ * A ≤ M := by
    have e1 : D₀ + 4 * κ * A = ∑ i ∈ S, s i / (c + s i) + (5 / 3 * (x / (c + x))
        + 4 * κ * (3 * a ^ 2 / 2 - a / 2 + (x ^ 2 + ∑ i ∈ S, s i ^ 2) / 4)) := by
      rw [hD₀, hAdef, hsplit fun t => t / (c + t), hsplit fun t => t ^ 2]; ring
    have e2 : 5 * (1 - x) / (1 + 5 * (b / 2) - x) = 5 * (y / (c + y)) := by
      rw [← hc, hxy, show 1 + 5 * c - (1 - 5 * y) = 5 * (c + y) by ring]
      field_simp; ring
    have e3 : (1 - x) ^ 2 / 5 = 5 * y ^ 2 := by rw [hxy]; ring
    have h := hpoly x hx0 hx1
    rw [e2, e3, ← hc] at h
    rw [e1]
    linarith
  -- arithmetic and geometric means again
  have hfin : 16 * κ * (D₀ * A) ≤ 16 * κ * 1 := by
    have h1 : 16 * κ * (D₀ * A) ≤ (D₀ + 4 * κ * A) ^ 2 := by
      nlinarith [sq_nonneg (D₀ - 4 * κ * A)]
    have h2 : (D₀ + 4 * κ * A) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hbound 2
    linarith
  have hgoal : 4 * (1 / 2 * ∑ i, s i / (b + 2 * s i) + 1 / 3 * (x / (b + 2 * x))) = D₀ := by
    simp only [hhalf, ← Finset.mul_sum]; rw [hD₀]; ring
  rw [hgoal]
  exact le_of_mul_le_mul_left hfin (by positivity)

/-- The first row, `(a, b, κ, M) = (2/3, 5/9, 1.44, 4.80)` (`main.tex` line 2810). -/
theorem strain_quartic_row₁ {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    5 / 3 * (x / (5 / 9 / 2 + x)) + 5 * (1 - x) / (1 + 5 * (5 / 9 / 2) - x)
      + 4 * 1.44 * (3 * (2 / 3) ^ 2 / 2 - 2 / 3 / 2 + (x ^ 2 + (1 - x) ^ 2 / 5) / 4) ≤ 4.80 := by
  have hd1 : 0 < 5 + 18 * x := by linarith
  have hd2 : 0 < 43 - 18 * x := by linarith
  have e1 : 5 / 3 * (x / (5 / 9 / 2 + x)) = 30 * x / (5 + 18 * x) := by
    rw [show (5 : ℝ) / 9 / 2 + x = (5 + 18 * x) / 18 by ring]; field_simp; ring
  have e2 : 5 * (1 - x) / (1 + 5 * (5 / 9 / 2) - x) = 90 * (1 - x) / (43 - 18 * x) := by
    rw [show (1 : ℝ) + 5 * (5 / 9 / 2) - x = (43 - 18 * x) / 18 by ring]; field_simp; ring
  rw [e1, e2, div_add_div _ _ hd1.ne' hd2.ne', ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  -- the difference is `559.872 (x² - 11/9 x + 1/5)²` plus a positive quadratic
  nlinarith [sq_nonneg (x ^ 2 - 11 / 9 * x + 1 / 5), sq_nonneg (x - 0.5127)]

/-- The second row, `(a, b, κ, M) = (7/15, 37/375, 15/4, 7.74)` (`main.tex` line 2811). -/
theorem strain_quartic_row₂ {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    5 / 3 * (x / (37 / 375 / 2 + x)) + 5 * (1 - x) / (1 + 5 * (37 / 375 / 2) - x)
      + 4 * (15 / 4) * (3 * (7 / 15) ^ 2 / 2 - 7 / 15 / 2 + (x ^ 2 + (1 - x) ^ 2 / 5) / 4)
      ≤ 7.74 := by
  have hd1 : 0 < 37 + 750 * x := by linarith
  have hd2 : 0 < 935 - 750 * x := by linarith
  have e1 : 5 / 3 * (x / (37 / 375 / 2 + x)) = 1250 * x / (37 + 750 * x) := by
    rw [show (37 : ℝ) / 375 / 2 + x = (37 + 750 * x) / 750 by ring]; field_simp; ring
  have e2 : 5 * (1 - x) / (1 + 5 * (37 / 375 / 2) - x) = 3750 * (1 - x) / (935 - 750 * x) := by
    rw [show (1 : ℝ) + 5 * (37 / 375 / 2) - x = (935 - 750 * x) / 750 by ring]; field_simp; ring
  rw [e1, e2, div_add_div _ _ hd1.ne' hd2.ne', ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  -- the difference is `2531250 (x² - 287/375 x - 3/100)²` plus a positive quadratic
  nlinarith [sq_nonneg (x ^ 2 - 287 / 375 * x - 3 / 100), sq_nonneg (x - 0.5484)]

/-- `D₀ A ≤ 1` for `(a, b) = (2/3, 5/9)`. -/
theorem strain_scalar_row₁ (s : Fin 6 → ℝ) (hs : ∀ i, 0 ≤ s i) (hsum : ∑ i, s i = 1) (x : ℝ)
    (hx : ∀ i, s i ≤ x) (hx' : ∃ i, s i = x) :
    4 * (1 / 2 * ∑ i, s i / (5 / 9 + 2 * s i) + 1 / 3 * (x / (5 / 9 + 2 * x)))
      * (3 * (2 / 3) ^ 2 / 2 - 2 / 3 / 2 + (∑ i, s i ^ 2) / 4) ≤ 1 :=
  strain_scalar_le_one (κ := 1.44) (M := 4.80) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ h0 h1 => strain_quartic_row₁ h0 h1) hs hsum
    hx hx'

/-- `D₀ A ≤ 1` for `(a, b) = (7/15, 37/375)`. -/
theorem strain_scalar_row₂ (s : Fin 6 → ℝ) (hs : ∀ i, 0 ≤ s i) (hsum : ∑ i, s i = 1) (x : ℝ)
    (hx : ∀ i, s i ≤ x) (hx' : ∃ i, s i = x) :
    4 * (1 / 2 * ∑ i, s i / (37 / 375 + 2 * s i) + 1 / 3 * (x / (37 / 375 + 2 * x)))
      * (3 * (7 / 15) ^ 2 / 2 - 7 / 15 / 2 + (∑ i, s i ^ 2) / 4) ≤ 1 :=
  strain_scalar_le_one (κ := 15 / 4) (M := 7.74) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ h0 h1 => strain_quartic_row₂ h0 h1) hs hsum
    hx hx'

set_option linter.unusedVariables false in -- `hC` is not needed
/-- The density of the test with `f = a √(e + ε)`, `ψ = 1 / √(e + ε)` at one point, for `d = 6`,
`h = 25/4`. The letters stand for `e = |∇u|²`, `q = tr Q²`, `g = |∇e|²`, `N = |∇du|²`, `C = Q : C`;
`hA5` is (E.A5). The term `Q : C` cancels, and everything that depends on `ε` is at most `ε` times
an integrable function. -/
theorem strain_density_le {a b e ε q g N C k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 6 ≤ k)
    (he : 0 ≤ e) (hε : 0 < ε) (hq : 0 ≤ q) (hqe : q ≤ e ^ 2) (hg : 0 ≤ g) (hN : 0 ≤ N)
    (hC : 0 ≤ C) (hkato : g ≤ 10 / 3 * e * N)
    (hA5 : (3 * a ^ 2 / 2 - a / 2 + q / (4 * e ^ 2)) * g ≤ b * e * N + 2 * C) :
    k * (a ^ 2 * g / (4 * (e + ε))) + 2 * (a * √(e + ε)) ^ 2 * e + g / (4 * (e + ε) ^ 3) * q
        - 2 * e * -(a * g / (4 * (e + ε) ^ 2))
        - 2 * (√(e + ε))⁻¹ * (a * g / (2 * √(e + ε)))
        - 4 * (a * √(e + ε)) * (√(e + ε))⁻¹ * q
        + 2 * (e - 4) * (√(e + ε))⁻¹ ^ 2 * q - 2 * (√(e + ε))⁻¹ ^ 2 * (C + q)
        + (25 / 4 - e) * (k * (a * √(e + ε)) ^ 2 - 2 * (a * √(e + ε)) * (√(e + ε))⁻¹ * e
          + (√(e + ε))⁻¹ ^ 2 * q)
      ≤ (2 * a ^ 2 + 2 * a - a ^ 2 * k) * e ^ 2 + (1 - 4 * a) * q - 15 / 4 * (q / e)
        + (a ^ 2 * k - 2 * a) * (25 / 4) * e + (b + 5 / 6 * a ^ 2 * (k - 6)) * N
        + ε * (2 * a ^ 2 * e + 25 / 4 * a ^ 2 * k + 15 / 4) := by
  obtain ⟨w, hw⟩ : ∃ w, w = e + ε := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; linarith
  have hew : e ≤ w := by rw [hw]; linarith
  rw [← hw]
  -- remove the square roots
  have hs : 0 < √w := Real.sqrt_pos.2 hwpos
  have hss : √w ^ 2 = w := Real.sq_sqrt hwpos.le
  have hinv : (√w)⁻¹ ^ 2 = 1 / w := by rw [inv_pow, hss, one_div]
  have hmul : √w * (√w)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have t1 : (a * √w) ^ 2 = a ^ 2 * w := by rw [mul_pow, hss]
  have t2 : 2 * (√w)⁻¹ * (a * g / (2 * √w)) = a * (g / w) := by
    have : 2 * (√w)⁻¹ * (a * g / (2 * √w)) = a * g * (√w)⁻¹ ^ 2 := by field_simp
    rw [this, hinv]; ring
  have t3 : ∀ c, c * (a * √w) * (√w)⁻¹ = c * a := fun c => by
    rw [mul_assoc, mul_assoc, hmul, mul_one]
  rw [t1, t2, t3, t3, hinv]
  -- the quotients
  set G := g / w with hG
  have hG0 : 0 ≤ G := by positivity
  have hgG : g = G * w := by rw [hG]; field_simp
  have hr : e / w ≤ 1 := (div_le_one hwpos).2 hew
  have hr0 : 0 ≤ e / w := by positivity
  have hqw2 : q / w ^ 2 ≤ q / e ^ 2 := by
    rcases he.eq_or_lt with h | h
    · have : q = 0 := le_antisymm (by rw [← h] at hqe; simpa using hqe) hq
      simp [this]
    · gcongr
  have hqwe : q / e - q / w ≤ ε := by
    rcases he.eq_or_lt with h | h
    · have : q = 0 := le_antisymm (by rw [← h] at hqe; simpa using hqe) hq
      simp [this, hε.le]
    · rw [div_sub_div _ _ h.ne' hwpos.ne', div_le_iff₀ (by positivity)]
      have : q * w - e * q = ε * q := by rw [hw]; ring
      rw [this]
      have h2 : q ≤ e * w := hqe.trans (by nlinarith)
      exact mul_le_mul_of_nonneg_left h2 hε.le
  have hqw : e * (q / w) ≤ q := by
    rw [← mul_div_assoc, div_le_iff₀ hwpos]; nlinarith
  have hqw0 : 0 ≤ q / w := by positivity
  have hk6 : 0 ≤ k - 6 := by linarith
  -- (E.A5) divided by `w`
  have p1 : G * (3 * a ^ 2 / 2 - a / 2 + q / (4 * e ^ 2)) ≤ b * N + 2 * (C / w) := by
    have h : G * (3 * a ^ 2 / 2 - a / 2 + q / (4 * e ^ 2)) ≤ (b * e * N + 2 * C) / w := by
      rw [le_div_iff₀ hwpos]
      calc _ = (3 * a ^ 2 / 2 - a / 2 + q / (4 * e ^ 2)) * g := by rw [hgG]; ring
        _ ≤ _ := hA5
    have h2 : (b * e * N + 2 * C) / w = b * N * (e / w) + 2 * (C / w) := by ring
    have h3 : b * N * (e / w) ≤ b * N * 1 := mul_le_mul_of_nonneg_left hr (by positivity)
    linarith
  -- the Kato term
  have p2 : G * (a ^ 2 * (k - 6) / 4) ≤ 5 / 6 * a ^ 2 * (k - 6) * N := by
    have h : G ≤ 10 / 3 * N := by
      rw [hG, div_le_iff₀ hwpos]
      have : e * N ≤ w * N := mul_le_mul_of_nonneg_right hew hN
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ a ^ 2 * (k - 6) / 4 by positivity)
    linarith
  -- the terms with `g`
  have p3 : k * (a ^ 2 * g / (4 * w)) + g / (4 * w ^ 3) * q - 2 * e * -(a * g / (4 * w ^ 2))
        - a * G
      ≤ G * (3 * a ^ 2 / 2 - a / 2 + q / (4 * e ^ 2)) + G * (a ^ 2 * (k - 6) / 4) := by
    have h : k * (a ^ 2 * g / (4 * w)) + g / (4 * w ^ 3) * q - 2 * e * -(a * g / (4 * w ^ 2))
        - a * G = G * (k * a ^ 2 / 4 + (q / w ^ 2) / 4 + a / 2 * (e / w) - a) := by
      rw [hgG]; field_simp; ring
    have h2 : q / (4 * e ^ 2) = (q / e ^ 2) / 4 := by ring
    rw [h, h2, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hG0
    have h3 : a / 2 * (e / w) ≤ a / 2 * 1 := mul_le_mul_of_nonneg_left hr (by positivity)
    linarith
  -- the terms with `w` and `q`
  have p4 : -(e * (k * (a ^ 2 * w))) ≤ -(k * a ^ 2 * e ^ 2) := by
    have h : e * e ≤ e * w := mul_le_mul_of_nonneg_left hew he
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ k * a ^ 2 by positivity)
    linarith
  have p5 : 2 * (e - 4) * (1 / w) * q - 2 * (1 / w) * (C + q) + (25 / 4 - e) * (1 / w * q)
      = e * (q / w) - 15 / 4 * (q / w) - 2 * (C / w) := by ring
  have p6 : a ^ 2 * w = a ^ 2 * e + a ^ 2 * ε := by rw [hw]; ring
  have p7 : (25 / 4 - e) * (k * (a ^ 2 * w) - 2 * a * e + 1 / w * q)
      = 25 / 4 * (k * (a ^ 2 * w)) + -(e * (k * (a ^ 2 * w))) - (25 / 4 - e) * (2 * a * e)
        + (25 / 4 - e) * (1 / w * q) := by ring
  rw [p7]
  have p8 : 2 * (a ^ 2 * w) * e = 2 * a ^ 2 * e ^ 2 + 2 * a ^ 2 * e * ε := by rw [p6]; ring
  have p9 : 25 / 4 * (k * (a ^ 2 * w)) = 25 / 4 * k * a ^ 2 * e + 25 / 4 * k * a ^ 2 * ε := by
    rw [p6]; ring
  rw [p8, p9]
  linarith

end HarmonicMap
