module

public import HarmonicMap.Defs.SelfWHLower
public import HarmonicMap.Defs.Harmonics
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary term for the angular degree-one derivative square

III.4F.1 of `main.tex`, (WH4). The density cancels the pole in the
derivative coefficient. At the equator the squared norm has derivative
zero, so its quotient by height agrees with the continuous divided
difference on the entire interval.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝓗" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))

private theorem wh_one_boundary_formula (s z v : ℝ) :
    s ^ 3 * ((6.3536 + 1.14 * s + 0.7789 / s) * (s / z + z / 2 + 0.35 * s * z)) * v =
      s ^ 2 * ((6.3536 + 1.14 * s) * s + 0.7789) *
        (s * (v / z) + (z / 2 + 0.35 * s * z) * v) := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases hz : z = 0
  · simp [hz]
  field_simp
  ring

/-- The boundary term in the square completion is continuous and vanishes at both poles. -/
theorem self_wh_one_boundary {V : ℝ → 𝓗} (hv : ContinuousOn V (Icc (-1) 1))
    (h0 : V 0 = 0) (hd : DifferentiableAt ℝ V 0) :
    let F := fun z => (1 - z ^ 2) ^ 3 * (selfWHOneD z * selfWHOneL z) * ‖V z‖ ^ 2
    ContinuousOn F (Icc (-1) 1) ∧ F (-1) = 0 ∧ F 1 = 0 := by
  intro F
  let g := fun z => ‖V z‖ ^ 2
  have cg : ContinuousOn g (Icc (-1) 1) := hv.norm.pow 2
  have dg : HasDerivAt g 0 0 := by
    simpa only [h0, inner_zero_left, mul_zero] using hd.hasDerivAt.norm_sq
  have cq : ContinuousOn (fun z => g z / z) (Icc (-1) 1) := by
    have cs : ContinuousOn (dslope g 0) (Icc (-1) 1) :=
      (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
        ⟨cg, dg.differentiableAt⟩
    refine cs.congr fun z _ => ?_
    by_cases hz : z = 0
    · rw [hz, dslope_same, dg.deriv, div_zero]
    have hg : g 0 = 0 := by simp [g, h0]
    rw [dslope_of_ne g hz, slope_def_field, hg, sub_zero, sub_zero]
  refine ⟨?_, by norm_num [F], by norm_num [F]⟩
  let s := fun z : ℝ => 1 - z ^ 2
  have cs : Continuous s := by unfold s; fun_prop
  have hc : ContinuousOn (fun z => s z ^ 2 * ((6.3536 + 1.14 * s z) * s z + 0.7789) *
      (s z * (g z / z) + (z / 2 + 0.35 * s z * z) * g z)) (Icc (-1) 1) := by
    fun_prop
  exact hc.congr fun z _ => wh_one_boundary_formula (s z) z (g z)

end HarmonicMap
