module

public import HarmonicMap.SixSphere.SelfNTUnits
import HarmonicMap.SixSphere.SelfNSSym
import HarmonicMap.SixSphere.SelfLIOperator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric matrix coefficients of the angular products

III.7B.8 of `main.tex`. Test the four angular products against
symmetric trace-free matrices and apply Frobenius duality.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The direct lowering product on the symmetric matrix units. -/
theorem self_nu_direct_r (x y : 𝔽) :
    ‖selfNTRead selfNTUnitR (fun T => selfNTDirect T x y)‖ ≤ 0.913 * ‖x‖ * ‖y‖ := by
  refine self_nt_sym _ (by positivity) ?_ ?_
  · intro X Y r
    simp only [selfNTDirect, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, real_inner_smul_left]
  · intro T ht hz
    rw [selfNTDirect, real_inner_comm]
    exact (self_ns_sym T ht hz y x).trans_eq (by ring)

/-- The shifted lowering product acquires the operator bound of the fixed matrix. -/
theorem self_nu_shift_r (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (x y : 𝔽) :
    ‖selfNTRead selfNTUnitR (fun T => selfNTShift S T x y)‖ ≤
      0.913 * 0.1203 * ‖x‖ * ‖y‖ := by
  have h : ‖toEuclideanLin S y‖ ≤ 0.1203 * ‖y‖ :=
    (self_li_operator S hs ht y).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hp) (norm_nonneg y))
  refine (self_nu_direct_r x (toEuclideanLin S y)).trans ?_
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 0.913 * ‖x‖ by positivity)).trans_eq (by ring)

/-- Frobenius bound for the raising product of (EV8). -/
theorem self_nu_raise (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (x y : 𝔽) :
    ‖selfNTRead selfNTUnitR (fun T => selfNIRaise S T x y)‖ ≤ 0.0248 * ‖x‖ * ‖y‖ := by
  refine self_nt_sym _ (by positivity) ?_ ?_
  · intro X Y r
    simp only [selfNIRaise, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul,
      smul_eq_mul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, real_inner_smul_right]
    ring
  · intro T hr hz
    exact (self_ns_raise S T hs ht hp hr hz x y).trans_eq (by ring)

/-- Frobenius bound for the symmetric tangential product of (EV8). -/
theorem self_nu_tangent (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (x y : 𝔽) :
    ‖selfNTRead selfNTUnitR (fun T => selfNITangent S T x y)‖ ≤ 0.0055 * ‖x‖ * ‖y‖ := by
  refine self_nt_sym _ (by positivity) ?_ ?_
  · intro X Y r
    simp only [selfNITangent, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul,
      smul_eq_mul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, real_inner_smul_right]
    ring
  · intro T hr hz
    exact (self_ns_tangent S T hs ht hp hr hz x y).trans_eq (by ring)

end HarmonicMap
