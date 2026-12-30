module

public import HarmonicMap.Defs.SelfWHSix
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp

/-!
# Continuity of the six low coefficients

III.4F.2 of `main.tex`. Each source coefficient is polynomial in
the radius, including at the two poles.
-/

public section

namespace HarmonicMap

/-- Continuity of all the scalar functions in the two tables. -/
theorem self_wh_six_continuous :
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    Continuous (fun t => t * selfWHSixEB (r t)) ∧
    Continuous (fun t => t * selfWHSixEV (r t)) ∧
    Continuous (fun t => selfWHSixOBB (r t)) ∧
    Continuous (fun t => selfWHSixOBV (r t)) ∧
    Continuous (fun t => selfWHSixOVB (r t)) ∧
    Continuous (fun t => selfWHSixOVV (r t)) := by
  intro r
  have hr : Continuous r := by unfold r; fun_prop
  have hb : Continuous selfWJCoeffB := by unfold selfWJCoeffB selfWJD; fun_prop
  have hv : Continuous selfWJCoeffV := by unfold selfWJCoeffV selfWJD; fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold selfWHSixEB
    fun_prop
  · unfold selfWHSixEV
    fun_prop
  · unfold selfWHSixOBB selfWHSixL
    fun_prop
  · unfold selfWHSixOBV selfWHSixL
    fun_prop
  · unfold selfWHSixOVB selfWHSixL
    fun_prop
  · unfold selfWHSixOVV selfWHSixL
    fun_prop

end HarmonicMap
