module

public import HarmonicMap.SixSphere.SelfLLTangent
import Mathlib.Tactic.Linarith

/-!
# Pointwise combination of the three angular tangents

III.6B.2 of `main.tex`, (EV5). The two complementary columns use the
same tangent before adding the extra potential on the third column.
The lowering column recovers the derivative coefficient of the other
two columns after including its shifted square.
-/

public section

namespace HarmonicMap

/-- The three tangent forms fit within the original potential and derivative terms. -/
theorem self_lm_point {p g δ c τ t Y A N U V W : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g)
    (ht : 0 < 1 - t ^ 2) (hy : 0 ≤ Y) (ha : 0 ≤ A) (hn : 0 ≤ N) :
    let r := Real.sqrt (1 - t ^ 2)
    let s := r ^ 2
    let d := (1.52 + c) * (g + δ)
    let k := 0.52 * g + δ
    let b := 6.1136 - τ
    let C := selfLLCA p g d τ
    let L := selfLLLA p g τ
    let B := 6.3536 + 1.14 * s
    let M := A + Y + N
    let R := V + U + W
    selfLLForm (selfLLCY p g d τ) (selfLLLY p g τ) k b t Y U +
      selfLLForm C L k b t A V + selfLLForm (C + 18.79) (L - 12.67) k b t N W ≤
      (selfHBY p r - 1.24 + g * (9.52 / s - 1.52)) * Y +
      (selfHBZ p r - 2.48 + g * (7.04 / s - 1.52)) * (M - Y) +
      (B - 5.74 + 0.52 * g / s) * U + (B - 0.24 + 0.52 * g / s) * (R - U) +
      (δ * (12 / s - 1.52) - c * (g + δ)) * M + δ / s * R +
      (6.12 + 12.67 * s) * (M - A - Y) + (14 * Y + 5.5 * U) -
      τ * (R + (1 - 6 * t ^ 2) * M) := by
  intro r s d k b C L B M R
  have hr : 0 < r := Real.sqrt_pos.2 ht
  have hs : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht.le
  have hr' : r ≤ 1 := by linarith only [hs, sq_nonneg t, sq_nonneg (r - 1)]
  obtain ⟨hY, hA⟩ := self_ll_tangent d τ hp hg hr hr'
  dsimp only [selfLLForm, R, M, B, L, C, b, k, s]
  rw [hs] at hY hA ⊢
  simp only [d, div_eq_mul_inv] at hY hA ⊢
  linarith only [mul_le_mul_of_nonneg_right hY hy, mul_le_mul_of_nonneg_right hA (add_nonneg ha hn)]

end HarmonicMap
