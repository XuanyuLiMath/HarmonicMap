module

public import HarmonicMap.SixSphere.SelfNTUnits
public import HarmonicMap.SixSphere.SelfNSSkew
public import HarmonicMap.SixSphere.SelfLIOperator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular factors for the skew matrix remainder

III.7B.8 of `main.tex`. Test the lowering and tangential rows on the
projected matrix units to bound their Frobenius norms in (FI17).
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The skew projection of the elementary tensor in the lowering row. -/
theorem self_nu_direct_n (x y : 𝔽) :
    ‖selfNTRead selfNTUnitN (fun N => selfNTDirect N x y)‖ ≤ 0.708 * ‖x‖ * ‖y‖ := by
  refine self_nt_skew _ (by positivity) ?_ ?_
  · intro X Y r
    simp only [selfNTDirect, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, real_inner_smul_left]
  · intro N hn
    unfold selfNTDirect
    rw [real_inner_comm]
    exact (self_ns_skew N hn y x).trans_eq (by ring)

/-- The fixed shift on the second input contributes its operator bound. -/
theorem self_nu_shift_n (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (x y : 𝔽) :
    ‖selfNTRead selfNTUnitN (fun N => selfNTShift S N x y)‖ ≤
      0.708 * 0.1203 * ‖x‖ * ‖y‖ := by
  apply (self_nu_direct_n x (toEuclideanLin S y)).trans
  have h : ‖toEuclideanLin S y‖ ≤ 0.1203 * ‖y‖ :=
    (self_li_operator S hs ht y).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hp) (norm_nonneg y))
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 0.708 * ‖x‖ by positivity)).trans_eq (by ring)

/-- The projected D row retains the scalar bound on skew tests. -/
theorem self_nu_d (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (x y : 𝔽) :
    ‖selfNTRead selfNTUnitN (fun N => selfNISkew S N x y)‖ ≤ 0.013 * ‖x‖ * ‖y‖ := by
  refine self_nt_skew _ (by positivity) ?_ ?_
  · intro X Y r
    simp only [selfNISkew, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, real_inner_smul_right]
    ring
  · intro N hn
    exact (self_ns_d S N hs ht hp hn x y).trans_eq (by ring)

end HarmonicMap
