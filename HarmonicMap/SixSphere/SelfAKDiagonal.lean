module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two diagonal coefficients at angular degree one

III.5A.2 of `main.tex`. Use the radius as variable in the strong skew term and
the cubic cost in (AK1).
-/

public section

namespace HarmonicMap

/-- Difference between the skew and symmetric potentials in (AK1). -/
theorem self_ak_skew {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let D := r * (39.6812 - 9.8865 * x)
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let V := (-6) * lam - D + 0.75 * V₀
    let Vₙ := (-4) * lam - D + V₀
    10.76 * r ≤ 5.61 + 5.16375 * s ∧ 5.61 + 5.16375 * s ≤ Vₙ - V := by
  intro s x k lam D V₀ V Vₙ
  have hs : 0 ≤ s := sq_nonneg _
  have hx : 0 ≤ 1 - s := sub_nonneg.mpr (pow_le_one₀ hr hr')
  constructor
  · unfold s
    linarith only [sq_nonneg (1 - r), hr']
  · unfold Vₙ V V₀ lam k x
    linarith only [hs, mul_nonneg hs hx, mul_nonneg (sq_nonneg s) hx]

/-- The coefficient of the lowering cubic in the shifted square. -/
theorem self_ak_lowering {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let t := r * (26.775 + 3.519 * x - 0.14025 * x ^ 2)
    V₀ = r * t ∧ 0 ≤ t ∧ t ≤ 26.775 ∧ t ^ 2 ≤ 26.775 ^ 2 * (1 - 0.70 * x) ∧
      3 / (16 * 155) * t ^ 2 ≤ 0.868 * (1 - 0.70 * x) := by
  intro s x V₀ t
  have hs : 0 ≤ s := sq_nonneg _
  have hx : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr hr')
  have hx' : x ≤ 1 := sub_le_self _ hs
  have ht : 0 ≤ t := by
    apply mul_nonneg hr
    nlinarith only [hx, hx']
  have h : t ^ 2 ≤ 26.775 ^ 2 * (1 - 0.70 * x) := by
    unfold t
    rw [mul_pow, show r ^ 2 = 1 - x by unfold x s; ring]
    linarith only [hx, sq_nonneg x, pow_nonneg hx 3, pow_nonneg hx 5,
      mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr hx')]
  refine ⟨?_, ht, ?_, h, ?_⟩
  · unfold V₀ t x s
    ring
  · nlinarith only [h, hx]
  · linarith only [h, hx']

end HarmonicMap
