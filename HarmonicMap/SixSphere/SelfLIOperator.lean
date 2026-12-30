module

public import HarmonicMap.SixSphere.SelfOCTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# Operator bound for the mean matrix

III.6B.1 of `main.tex`, (EV4). Rescale the trace-free operator
estimate by the parameter used for the strong mean.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The normalized symmetric mean has operator norm at most `0.1203 * p`. -/
theorem self_li_operator (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (b : 𝔽) :
    let p := 52 * ‖S‖ / 6.85
    ‖toEuclideanLin S b‖ ≤ 0.1203 * p * ‖b‖ := by
  intro p
  have h := pow_le_pow_left₀ (norm_nonneg _) (self_oc_theta_operator S hs ht b) 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h
  unfold p
  apply le_of_sq_le_sq _ (by positivity)
  norm_num at h ⊢
  linarith! only [h, sq_nonneg (‖S‖ * ‖b‖)]

end HarmonicMap
