module

public import HarmonicMap.Defs.SelfRadialPair
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial differentiation of an angular pairing

III.2C.4 (HT2), `main.tex` lines 11444–11482. The two inputs are
arrays of scalar L² classes. For a fixed direction the derivative
acts on each input separately, with the same change of variable.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => Fin 6 → 𝓛

/-- Continuity of the contraction pairing also allows a varying direction. -/
theorem self_pair_continuous {s : Set ℝ} {d : ℝ → 𝔽} {x y : ℝ → 𝓑}
    (hd : ContinuousOn d s) (hx : ContinuousOn x s) (hy : ContinuousOn y s) :
    ContinuousOn (fun t => selfPairI (d t) (x t) (y t)) s := by
  have hX : ContinuousOn (fun t => selfModeContract (x t)) s := by
    unfold selfModeContract
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact (sphereMul 5 (EuclideanSpace.single k 1)).continuous.comp_continuousOn
      (continuousOn_pi.mp hx k)
  have hY : ContinuousOn (fun t => selfModeAxis (d t) (y t)) s := by
    unfold selfModeAxis
    refine continuousOn_finsetSum _ fun k _ => ?_
    have hk : ContinuousOn (fun t => d t k) s :=
      (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ).continuous.comp_continuousOn hd
    exact hk.smul (continuousOn_pi.mp hy k)
  exact hX.inner hY

/-- Product rule for the contraction pairing in a fixed direction. -/
theorem self_pair_derivative (d : 𝔽) {x y : ℝ → 𝓑} {X Y : 𝓑} {t : ℝ}
    (hx : HasDerivAt x ((1 - t ^ 2)⁻¹ • X) t) (hy : HasDerivAt y ((1 - t ^ 2)⁻¹ • Y) t) :
    HasDerivAt (fun z => selfPairI d (x z) (y z))
      ((selfPairI d X (y t) + selfPairI d (x t) Y) / (1 - t ^ 2)) t := by
  have hX : HasDerivAt (fun z => selfModeContract (x z))
      ((1 - t ^ 2)⁻¹ • selfModeContract X) t := by
    unfold selfModeContract
    rw [Finset.smul_sum]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h := (sphereMul 5 (EuclideanSpace.single k 1)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp hx k)
    rw [Pi.smul_apply, map_smul] at h
    exact h
  have hY : HasDerivAt (fun z => selfModeAxis d (y z))
      ((1 - t ^ 2)⁻¹ • selfModeAxis d Y) t := by
    unfold selfModeAxis
    rw [Finset.smul_sum]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h := (hasDerivAt_pi.mp hy k).const_smul (d k)
    rw [Pi.smul_apply, smul_comm (d k)] at h
    exact h
  refine (hX.inner ℝ hY).congr_deriv ?_
  rw [real_inner_smul_right, real_inner_smul_left, ← mul_add, add_comm, ← div_eq_inv_mul]
  rfl

end HarmonicMap
