module

public import HarmonicMap.SixSphere.SelfPairAlgebra
public import HarmonicMap.SixSphere.SelfModeAdd
import HarmonicMap.Sphere.LadderPolar
import Mathlib.Tactic.Ring

/-!
# Scaling the two cubic coefficients

III.6A.5 of `main.tex`. Collect the undifferentiated and differentiated
parts of a scalar multiple before applying the correction (EC5).
-/

open MeasureTheory Metric Set Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Move a scalar multiplier out of the cubic field. -/
theorem self_lb_scale (J d e : 𝔽) (x y : 𝓑) (t : ℝ) :
    selfModeInteraction J d e x (t • y) = t * selfModeInteraction J d e x y := by
  have he : selfModeAxis d (t • y) = t • selfModeAxis d y := by
    simp only [selfModeAxis, Pi.smul_apply, smul_sum]
    exact sum_congr rfl fun k _ => smul_comm (d k) t (y k)
  rw [selfModeInteraction, selfModeInteraction, he]
  simp only [selfModeProduct, selfModeContract, Pi.smul_apply, map_smul, ← smul_sum,
    real_inner_smul_left, real_inner_smul_right, ← mul_sum, mul_add]

/-- Put the derivative of the scalar multiplier into L. -/
theorem self_lb_correct (J M H D : 𝔽) (c r : ℝ) (y z : 𝓑) :
    let L := c • H - r • D
    selfModeInteraction J (M - H) (M + H) y (c • z) -
      r * selfModeInteraction 0 (-D) D y z =
      selfModeInteraction (c • J) (c • M - L) (c • M + L) y z := by
  intro L
  have hp : selfModeProduct (c • J) y z = c * selfModeProduct J y z := by
    simp only [selfModeProduct, sphereMul_smul, real_inner_smul_left, mul_sum]
  rw [self_lb_scale, self_pair_skew, self_pair_form, self_pair_form, hp]
  simp only [L, self_pair_add, self_pair_sub, self_pair_smul]
  ring

/-- Scaling the skew interaction when the quadratic is differentiated. -/
theorem self_lb_skew_scale (D : 𝔽) (t : ℝ) (y z : 𝓑) :
    selfModeInteraction 0 (-(t • D)) (t • D) y z = t * selfModeInteraction 0 (-D) D y z := by
  rw [self_pair_skew, self_pair_skew, self_pair_smul, self_pair_smul, mul_sub]

end HarmonicMap
