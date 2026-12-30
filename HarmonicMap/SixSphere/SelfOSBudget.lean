module

public import HarmonicMap.SixSphere.SelfOSPay
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The symmetric payment from the global budget

III.5F.3 of `main.tex`. The first angular column has
mass at most the mixed quadratic plus the even tail. Its
projection is bounded by the mixed quadratic alone.
-/

public section

namespace HarmonicMap

/-- Allocate (5F.5) from (G18) with the spread and scale in the matched frame. -/
theorem self_os_budget {p v s ℓ m b n₀ n₁ n₂ W X Y : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : p ^ 2 ≤ 17 * s * v)
    (hv : 0 ≤ v) (hv' : v ≤ 0.059) (hs : 0 ≤ s) (hs' : s ≤ 1) (hl : 0 ≤ ℓ)
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hx' : X ≤ n₁ + W) (hy' : Y ≤ n₁)
    (hg : 0.507 * s * v + 0.0315 * (s * ℓ) + 3.2 * m ^ 2 +
      (0.55 + 2.41 * ℓ) * n₀ + ((4.41 - 2.19 * Real.sqrt (v / 0.059) + 2.84 * ℓ) * n₁ +
        (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W) < 0.03460 * s)
    (hb : p = 52 * b / 6.85) :
    let t := min 2.45 (3.52 - 2.14 * p)
    let u := 0.17 * p ^ 2 / (1 - 0.86 * p ^ 2)
    0.8 * u * X + t * u * Y ≤ 0.34 * b ^ 2 := by
  intro t u
  let w := Real.sqrt (v / 0.059)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw' : w ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.059)).mpr (by simpa using hv'))
  have hw₂ : w ^ 2 * 0.059 = v :=
    (eq_div_iff (by norm_num : (0.059 : ℝ) ≠ 0)).mp (Real.sq_sqrt (by positivity))
  have hpw : p ^ 2 ≤ 1.003 * w ^ 2 := by
    linarith only [h, hw₂, mul_le_mul_of_nonneg_right hs' hv]
  have hc : 0.8 * X + (3.61 - 2.19 * w) * Y ≤ 0.0346 * (1 - 0.864 * w ^ 2) := by
    have hA : 0.8 * X + (3.61 - 2.19 * w) * Y ≤ 0.0346 * s - 0.507 * s * v := by
      have hn := mul_le_mul_of_nonneg_left hy' (show 0 ≤ 3.61 - 2.19 * w by
        linarith only [hw'])
      unfold w at hn ⊢
      linarith only [hn, hx', hg, h₀, h₂, mul_nonneg hl h₀, mul_nonneg hl h₁,
        mul_nonneg hl h₂, mul_nonneg hs hl, sq_nonneg m]
    have hB := mul_le_mul_of_nonneg_right hs' (show 0 ≤ 0.0346 - 0.507 * v by
      linarith only [hv'])
    linarith only [hA, hB, hw₂, hv]
  have hpay := self_os_pay hp hp' hw hw' hpw hx hy hc
  rw [show 6.85 / 52 * p = b by rw [hb]; ring] at hpay
  exact hpay

end HarmonicMap
