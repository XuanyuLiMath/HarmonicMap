module

public import HarmonicMap.Defs.SelfLU
import Mathlib.Tactic.FunProp

/-!
# Continuity of the angular column prices

III.6B.3 of `main.tex`. At fixed weights the six terms in (6B.4)
are continuous functions of the scalar and matrix inputs.
-/

open Set
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Continuity of the one-column price with all weights fixed. -/
theorem self_lu_price_continuous (w y z n : ℝ) : Continuous (selfLUPrice w y z n) := by
  let u := w / (w - 1)
  let v := 5 * u / (5 * u - 3)
  have he : selfLUPrice w y z n = fun X : 𝓧 =>
      w * y * (5 / 36 * X.1 ^ 2) + u * y * (1 / 144 * ‖X.2.1‖ ^ 2) +
      z * (3 / 16 * ‖X.2.2.1‖ ^ 2 + 1 / 24 * ‖X.2.2.2.1‖ ^ 2) +
      v * n * (1 / 60 * ‖X.2.2.2.2.1‖ ^ 2 + 0.30 * ‖X.2.2.2.2.2‖ ^ 2) := by
    funext ⟨h, S, A, T, N, R⟩
    rfl
  rw [he]
  fun_prop

/-- The two-column price is continuous up to the poles of the height interval. -/
theorem self_lu_pair_continuous (w y z n : ℝ) {X Y : ℝ → 𝓧}
    (hx : ContinuousOn X (Icc (-1) 1)) (hy : ContinuousOn Y (Icc (-1) 1)) :
    ContinuousOn (fun t => selfLUPair w y z n (X t) (Y t)) (Icc (-1) 1) := by
  have h := self_lu_price_continuous w y z n
  exact ((h.comp_continuousOn hx).div_const 20).add ((h.comp_continuousOn hy).div_const 280)

end HarmonicMap
