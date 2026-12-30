module

public import HarmonicMap.SixSphere.SelfModeTrace
public import HarmonicMap.SixSphere.SelfAngularIdentity
import HarmonicMap.Calculus.LinearHomExt
import Mathlib.Tactic.Ring

/-!
# Subtracting the angular identity from the trace

III.4C.1 of `main.tex`. The position vector has angular trace five.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The displacement has trace five less than the projected map. -/
theorem self_xy_one_trace_shift {p : 𝔽 → 𝔽} (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ)
    (η : 𝕋) :
    let b := EuclideanSpace.basisFun (Fin 6) ℝ
    (∑ i, ⟪fderiv ℝ (homExt fun w => p w - w) η (b i), b i⟫) + 5 =
      ∑ i, ⟪fderiv ℝ (homExt p) η (b i), b i⟫ := by
  intro b
  have h : ContDiffOn ℝ ∞ (homExt fun w => p w - w) {0}ᶜ :=
    hp.sub (contDiffOn_homExt_clm (d := 5) (ContinuousLinearMap.id ℝ 𝔽))
  rw [self_mode_trace h, self_mode_trace hp, self_angular_current_sub hp η.2, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp η.2]
  ring

end HarmonicMap
