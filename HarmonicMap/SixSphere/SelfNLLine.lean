module

public import HarmonicMap.Defs.SelfNL
public import HarmonicMap.SixSphere.SelfMPPair
import Mathlib.Tactic.FunProp

/-!
# Linearity of the signed radial coefficients

III.7B.5–7 of `main.tex`. The three coefficients scale linearly
and the squared norm of the remaining modes scales quadratically.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Project a linear combination of two continuous height profiles. -/
theorem self_nl_proj_line (a : 𝔼) (ha : ‖a‖ = 1) {F G : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hg : ContinuousOn G (Icc (-1) 1)) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLProj ν (fun t => F t + c * G t) = selfNLProj ν F + c • selfNLProj ν G := by
  intro ν
  have h₇ : Continuous selfNHSeven := by unfold selfNHSeven; fun_prop
  obtain ⟨h₃, -, h₅, -⟩ := self_mg_mode
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact self_mp_line a ha h₃.continuousOn hf hg c
  · exact self_mp_line a ha h₅.continuousOn hf hg c
  · exact self_mp_line a ha h₇.continuousOn hf hg c

private theorem nl_scale (ν : Measure ℝ) (F : ℝ → ℝ) (c : ℝ) (H : ℝ → ℝ) :
    (∫ t, H t * (c * F t) ∂ν) = c * ∫ t, H t * F t ∂ν := by
  have he (t : ℝ) : H t * (c * F t) = c * (H t * F t) := mul_left_comm _ _ _
  simp_rw [he, integral_const_mul]

/-- The projected triple scales for every measure and profile. -/
theorem self_nl_proj_scale (ν : Measure ℝ) (F : ℝ → ℝ) (c : ℝ) :
    selfNLProj ν (fun t => c * F t) = c • selfNLProj ν F := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact nl_scale ν F c selfMGThree
  · exact nl_scale ν F c selfMGFive
  · exact nl_scale ν F c selfNHSeven

/-- Removing the first four modes preserves quadratic scaling of the mass. -/
theorem self_nl_tail_scale (ν : Measure ℝ) (F : ℝ → ℝ) (c : ℝ) :
    selfNHTail ν (fun t => c * F t) = c ^ 2 * selfNHTail ν F := by
  simp only [selfNHTail, selfMOTail, nl_scale, mul_pow, integral_const_mul, mul_sub]

end HarmonicMap
