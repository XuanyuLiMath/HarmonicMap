module

public import HarmonicMap.SixSphere.SelfEvenEntry
public import HarmonicMap.Defs.QuadraticOp
import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.SphereMul
import HarmonicMap.Analysis.QuadraticLadder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The constant part of a diagonal multiplier on a quadratic

III.3C.2, `main.tex` lines 12503–12514, (3C.2). Two downward steps
extract each diagonal entry. Their weighted sum gives the constant
projection whose squared norm accounts for the subtraction of 2/63.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The squared constant projection is 2/63 times the squared trace pairing. -/
theorem self_even_constant (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : Fin 7 → ℝ)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    ‖(sphericalHarmonic 6 0).starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) c φ)‖ ^ 2 =
      2 / 63 * (∑ i, c i * selfEvenEntry e φ i i) ^ 2 := by
  let Z := fun i => dirStep 6 0 (e i) (dirStep 6 1 (e i) φ)
  let P := (sphericalHarmonic 6 0).starProjection
    (quadraticOp (fun i => sphereMul 6 (e i)) c φ)
  let t := ∑ i, c i * selfEvenEntry e φ i i
  have hp : P = ∑ i, c i • Z i := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (dirStep_mem _ _ _)) ?_
    intro w hw
    rw [inner_sub_left, sub_eq_zero, quadraticOp_apply, sum_inner, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    unfold Z
    rw [real_inner_smul_left, real_inner_smul_left, sphereMul_symm, sphereMul_symm,
      real_inner_comm _ φ, self_rotation_lower_pair (j := 0) (e i) (e i) hw hφ,
      real_inner_comm]
  have hz (i) : ⇑(Z i) =ᵐ[μ] fun _ => selfEvenEntry e φ i i / Real.sqrt (63 / 2) :=
    (self_even_entry e hφ i i).1
  have he : ⇑P =ᵐ[μ] fun _ => t / Real.sqrt (63 / 2) := by
    rw [hp]
    filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i => c i • Z i),
      ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (Z i), ae_all_iff.mpr hz] with ξ hs hm hξ
    unfold t
    rw [hs, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [hm i, Pi.smul_apply, smul_eq_mul, hξ i, mul_div_assoc]
  have hn : ‖P‖ ^ 2 = (t / Real.sqrt (63 / 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
    simp [sq]
  change ‖P‖ ^ 2 = 2 / 63 * t ^ 2
  rw [hn, div_pow, Real.sq_sqrt (by norm_num)]
  ring

end HarmonicMap
