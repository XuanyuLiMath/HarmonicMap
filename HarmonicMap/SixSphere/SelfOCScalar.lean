module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scalar cost of the odd average and the quadratic

III.5D.3 of `main.tex`, (OC2). An affine upper bound in squared
height controls both terms involving the lowering multiplier.
-/

public section

namespace HarmonicMap

/-- Bound the lowering multiplier by the radial expression in (OC2). -/
theorem self_oc_scalar_multiplier {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    let t := Real.sqrt 5 / 12 * r * (60.3075 - 6.477 * s - 0.2805 * s ^ 2)
    0 ≤ t ∧ t ≤ 9.98 * r * (1 + 0.132 * x) := by
  intro s x t
  have hx : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr hr')
  have hs : 0 ≤ s := sq_nonneg r
  have hs' : s ≤ 1 := sub_nonneg.mp hx
  have hc : 0 ≤ 60.3075 - 6.477 * s - 0.2805 * s ^ 2 := by
    linarith only [hs', pow_le_one₀ hs hs' (n := 2)]
  have h₅ : Real.sqrt 5 ≤ 2.2361 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  unfold t
  refine ⟨by positivity, ?_⟩
  have hu : Real.sqrt 5 / 12 * (60.3075 - 6.477 * s - 0.2805 * s ^ 2) ≤
      9.98 * (1 + 0.132 * x) := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_right h₅ hc, hs', sq_nonneg (1 - s)]
  linarith only [mul_le_mul_of_nonneg_left hu hr]

private theorem oc_scalar_first {s t p : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : 0 ≤ p)
    (ht : 0 ≤ t) (hu : t ≤ 9.98 * (1 - 0.368 * (1 - s))) :
    (t + 3.56 * p) ^ 2 / (32.41 + 6.38 * s) ≤ 2.57 + 1.84 * p + 0.392 * p ^ 2 := by
  have ht' : t ≤ 9.98 := by linarith only [hu, hs']
  have h₀ : t ^ 2 ≤ 2.57 * (32.41 + 6.38 * s) := by
    linarith only [mul_le_mul_of_nonneg_left ht' ht, hu, hs']
  have h₁ : 2 * 3.56 * t ≤ 1.84 * (32.41 + 6.38 * s) := by
    linarith only [hu, hs']
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₀, mul_le_mul_of_nonneg_right h₁ hp, sq_nonneg p,
    mul_nonneg hs (sq_nonneg p)]

/-- The two complementary costs and the variance charge in (OC2). -/
theorem self_oc_scalar {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let t := Real.sqrt 5 / 12 * r * (60.3075 - 6.477 * s - 0.2805 * s ^ 2)
    2.86 / 7 + (t + 3.56 * p) ^ 2 / (32.41 + 6.38 * s) +
      (7.114 * p) ^ 2 / (31.01 + 6.38 * s) ≤ 3.26 + 5.76 * p ^ 2 := by
  intro s t
  have hs : 0 ≤ s := sq_nonneg r
  have hs' : s ≤ 1 := pow_le_one₀ hr hr'
  obtain ⟨ht, hu⟩ := self_oc_scalar_multiplier hr hr'
  have hv : t ≤ 9.98 * (1 - 0.368 * (1 - s)) := by
    refine hu.trans ?_
    change 9.98 * r * (1 + 0.132 * (1 - s)) ≤ _
    have h : 2 * r ≤ 1 + s := by unfold s; linarith only [sq_nonneg (1 - r)]
    linarith only [h, mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr hs')]
  have h₂ : (7.114 * p) ^ 2 / (31.01 + 6.38 * s) ≤ 1.638 * p ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg p, mul_nonneg hs (sq_nonneg p)]
  refine (add_le_add (add_le_add le_rfl (oc_scalar_first (t := t) hs hs' hp ht hv)) h₂).trans ?_
  linarith only [sq_nonneg (p - 1 / 4), hp]

end HarmonicMap
