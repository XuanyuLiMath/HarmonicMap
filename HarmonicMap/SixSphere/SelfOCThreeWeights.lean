module

public import HarmonicMap.Defs.SelfHB
public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.SixSphere.SelfECRaw
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Continuity of the two angular costs

III.5E.1 of `main.tex`. The square root in the output cost
extends to the endpoints of the latitude interval.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

local notation "𝓑" => (Fin 6 → 𝓛)

/-- Continuity for the trace and the quadratic output of (OC3). -/
theorem self_oc_three_weights {B D : ℝ → 𝓑}
    (cB : ContinuousOn B (Icc (-1) 1)) (cD : ContinuousOn D (Icc (-1) 1)) :
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let L := fun t => (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (B t k))
    let A := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (D t k))
    let U := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D t k))
    let H := fun t => ‖L t‖ ^ 2
    let W := fun t => selfOCZ (r t) * ‖A t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        ((∑ k, ‖D t k‖ ^ 2) - ‖A t‖ ^ 2 - ‖U t‖ ^ 2) + selfOCY (r t) * ‖U t‖ ^ 2
    ContinuousOn H (Icc (-1) 1) ∧ ContinuousOn W (Icc (-1) 1) := by
  intro s r L A U H W
  have cont (n : ℕ) (v : ℝ) {F : ℝ → 𝓑} (c : ContinuousOn F (Icc (-1) 1)) :
      ContinuousOn (fun t => ‖v • (∑ k, degreeStep 5 n k (F t k))‖ ^ 2) (Icc (-1) 1) := by
    have cu : ContinuousOn (fun t => ∑ k, degreeStep 5 n k (F t k)) (Icc (-1) 1) :=
      continuousOn_finsetSum _ fun k _ =>
        (degreeStep 5 n k).continuous.comp_continuousOn (continuousOn_pi.mp c k)
    exact (cu.const_smul v).norm.pow 2
  have cm : ContinuousOn (fun t => ∑ k, ‖D t k‖ ^ 2) (Icc (-1) 1) :=
    continuousOn_finsetSum _ fun k _ => (continuousOn_pi.mp cD k).norm.pow 2
  have ca := cont 3 (selfModeU 2)⁻¹ cD
  have cu := cont 1 (selfModeV 2)⁻¹ cD
  have cz : ContinuousOn (fun t => selfOCZ (r t)) (Icc (-1) 1) := by
    unfold selfOCZ r s
    fun_prop
  have cy : ContinuousOn (fun t => selfOCY (r t)) (Icc (-1) 1) := by
    unfold selfOCY r s
    fun_prop
  have cs : ContinuousOn (fun t => 12.67 * s t) (Icc (-1) 1) := by unfold s; fun_prop
  exact ⟨cont 0 (selfModeV 1)⁻¹ cB, ((cz.mul ca).add (((cz.add continuousOn_const).add cs).mul
    ((cm.sub ca).sub cu))).add (cy.mul cu)⟩

end HarmonicMap
