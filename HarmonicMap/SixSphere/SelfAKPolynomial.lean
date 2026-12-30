module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two radial polynomials in (AK2)

III.5A.3 of `main.tex`. After the common term D₀ cancels, each
remainder is a nonnegative combination of s, s(1−s) and s²(1−s).
-/

public section

namespace HarmonicMap

/-- Lower bounds for the symmetric and skew diagonal coefficients of (AK2). -/
theorem self_ak_polynomial {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let D := r * (39.6812 - 9.8865 * x)
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let V := (-6) * lam - D + 0.75 * V₀
    let Vₙ := (-4) * lam - D + V₀
    33.37 + 37.27 * s + 2.72 * s * x ≤ 50.2 + 13.5 * s + V - 0.0335 * V₀ + D ∧
    38.98 + 43.33 * s + 3.58 * s * x ≤ 50.2 + 13.5 * s + Vₙ + D := by
  intro s x k lam D V₀ V Vₙ
  have hs : 0 ≤ s := sq_nonneg _
  have hx : 0 ≤ 1 - s := sub_nonneg.mpr (pow_le_one₀ hr hr')
  unfold V Vₙ V₀ lam k x
  constructor <;> linarith only [hs, mul_nonneg hs hx, mul_nonneg (sq_nonneg s) hx]

end HarmonicMap
