module

public import HarmonicMap.SixSphere.SelfLBSym
import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Norm of the normal contraction in the angular source

III.6B.1 of `main.tex`, (EV3). The contraction carries a factor √6,
while the fourth moment of the trace-free quadratic contributes 1/24.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The normal contraction has half the Frobenius norm of its matrix. -/
theorem self_lh_norm (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    ‖selfModeContract (selfLBField S)‖ = ‖S‖ / 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) zero_le_two)).mp
  rw [← real_inner_self_eq_norm_sq, (self_lb_sym S hs ht).1, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt (by norm_num),
    self_la_quadratic_pair S S hs ht hs ht, self_ak_trace]
  ring

end HarmonicMap
