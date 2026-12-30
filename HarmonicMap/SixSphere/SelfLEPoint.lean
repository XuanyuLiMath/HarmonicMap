module

public import HarmonicMap.Defs.SelfLE
public import HarmonicMap.SixSphere.SelfLEColumns
public import HarmonicMap.SixSphere.SelfLEMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pointwise bound for the high angular average

III.6B.1 of `main.tex`, (EV1). Apply the matrix estimate to each
projected column and combine the two estimates in the dual norm.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- All three terms of the column price are nonnegative when the trace weight exceeds one. -/
theorem self_le_price_nonneg (w h : ℝ) (hw : 1 < w) (S N : 𝕄) :
    0 ≤ selfLEPrice w h S N := by
  let u := w / (w - 1)
  let v := 5 * u / (5 * u - 3)
  change 0 ≤ w * h ^ 2 + u * ‖S‖ ^ 2 + v * ‖N‖ ^ 2
  have hw₀ : 0 < w := by linarith
  have hu : 1 < u := (one_lt_div (sub_pos.mpr hw)).mpr (by linarith)
  have hu₀ : 0 < u := by linarith
  have hv : 0 < v := div_pos (by positivity) (by linarith)
  positivity

/-- The two-column estimate in (EV1) before integration in the height variable. -/
theorem self_le_point (b v y : 𝔽) (w C h k : ℝ) (hw : 1 < w) (hc : 0 < C)
    (S N T R : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (hn : Nᵀ = -N)
    (hs' : Tᵀ = T) (ht' : T.trace = 0) (hn' : Rᵀ = -R) :
    -(20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) / (4 * C) * selfLEPair w h k S N T R ≤
      C * ‖y‖ ^ 2 + ⟪selfLEAct h S N b + selfLEAct k T R v, y⟫ :=
  self_le_columns b v (selfLEAct h S N b) (selfLEAct k T R v) y
    (self_le_price_nonneg w h hw S N) (self_le_price_nonneg w k hw T R) hc
    (self_le_matrix b h w hw S N hs ht hn) (self_le_matrix v k w hw T R hs' ht' hn')

end HarmonicMap
