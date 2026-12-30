module

public import HarmonicMap.Defs.SelfLD
import HarmonicMap.SixSphere.SelfAKDiagonalSplit
import HarmonicMap.SixSphere.SelfLBGamma
import Mathlib.Tactic.FunProp

/-!
# Regularity of the two quadratic sources

III.6B.3 of `main.tex`. The fixed source and the coefficients of the
varying source extend continuously to both poles.
-/

open Set

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Continuity of the radial profiles in both sources on the angular quadratic. -/
theorem self_ls_profiles (b v : 𝔽) (h₀ : ℝ) :
    let I := Icc (-1 : ℝ) 1
    ContinuousOn (selfLCVector b v h₀) I ∧ ContinuousOn (selfLCLower b v) I ∧
      ContinuousOn (selfLCRaise b v) I ∧ ContinuousOn (selfLCTangent b v) I ∧
      ContinuousOn (selfLAU b v) I ∧ ContinuousOn (selfLAM b v) I ∧
      ContinuousOn (selfLAH b v) I ∧ ContinuousOn (selfLDA b v) I ∧
      ContinuousOn selfLCNu I ∧ ContinuousOn (selfPairD b v) I := by
  intro I
  have hν : Continuous selfLCNu := continuous_const.mul self_ak_ratio.1
  have hν' : Continuous selfLCNuT := continuous_const.mul self_lb_gamma.2.2.1
  have hV : Continuous selfLCV := hν.sub continuous_const
  have hd : Continuous (selfPairDOne b v) := by unfold selfPairDOne; fun_prop
  have hD : Continuous (selfPairD b v) := by unfold selfPairD; fun_prop
  have hP : Continuous (selfPairP b v) := by unfold selfPairP; fun_prop
  have hU : Continuous (selfLAU b v) := by unfold selfLAU selfLAUB selfLAUV; fun_prop
  have hM : Continuous (selfLAM b v) := by unfold selfLAM selfOCFiveMB selfOCFiveMV; fun_prop
  have hH : Continuous (selfLAH b v) := by unfold selfLAH; fun_prop
  have hA : Continuous (selfLDA b v) := by unfold selfLDA; fun_prop
  have h₃ : Continuous (selfLCAThree b v) := by unfold selfLCAThree; fun_prop
  have hm : Continuous (selfLCMean b v) := by unfold selfLCMean; fun_prop
  refine ⟨?_, ?_, ?_, ?_, hU.continuousOn, hM.continuousOn, hH.continuousOn,
    hA.continuousOn, hν.continuousOn, hD.continuousOn⟩
  · unfold selfLCVector
    fun_prop
  · unfold selfLCLower
    fun_prop
  · unfold selfLCRaise
    fun_prop
  · unfold selfLCTangent
    fun_prop

end HarmonicMap
