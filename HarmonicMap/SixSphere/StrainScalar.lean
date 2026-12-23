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
  sorry

/-- The first row, `(a, b, κ, M) = (2/3, 5/9, 1.44, 4.80)` (`main.tex` line 2810). -/
theorem strain_quartic_row₁ {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    5 / 3 * (x / (5 / 9 / 2 + x)) + 5 * (1 - x) / (1 + 5 * (5 / 9 / 2) - x)
      + 4 * 1.44 * (3 * (2 / 3) ^ 2 / 2 - 2 / 3 / 2 + (x ^ 2 + (1 - x) ^ 2 / 5) / 4) ≤ 4.80 := by
  sorry

/-- The second row, `(a, b, κ, M) = (7/15, 37/375, 15/4, 7.74)` (`main.tex` line 2811). -/
theorem strain_quartic_row₂ {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    5 / 3 * (x / (37 / 375 / 2 + x)) + 5 * (1 - x) / (1 + 5 * (37 / 375 / 2) - x)
      + 4 * (15 / 4) * (3 * (7 / 15) ^ 2 / 2 - 7 / 15 / 2 + (x ^ 2 + (1 - x) ^ 2 / 5) / 4)
      ≤ 7.74 := by
  sorry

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
  sorry

end HarmonicMap
