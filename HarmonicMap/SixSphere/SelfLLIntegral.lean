module

public import HarmonicMap.Defs.SelfLL
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfOCHeight
import Mathlib.Tactic.Ring

/-!
# Integrating the tangent form of the angular quadratic

III.6B.2 of `main.tex`, (EV5). Separate the ordinary gradient from
the two weighted derivative terms. Both inverse-radius contributions
are integrable in the signed height law.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integral decomposition of a scalar entry of the angular quadratic in (EV5). -/
theorem self_ll_integral (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (C L k b : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let F := fun t => selfLLForm C L k b t (f t ^ 2) (D t ^ 2)
    Integrable F ν ∧ (∫ t, F t ∂ν) =
      C * (∫ t, f t ^ 2 ∂ν) + L * (∫ t, t ^ 2 * f t ^ 2 ∂ν) +
      k * ((∫ t, D t ^ 2 / s t ∂ν) + 12 * (∫ t, f t ^ 2 / s t ∂ν)) +
      b * (∫ t, D t ^ 2 ∂ν) + 1.14 * (∫ t, s t * D t ^ 2 ∂ν) := by
  intro ν s F
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have i₀ : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
  have i₂ : Integrable (fun t => t ^ 2 * f t ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_id.pow 2).mul (hf.pow 2))
  have iD : Integrable (fun t => D t ^ 2) ν := self_pair_integrable a ha (hD.pow 2)
  have isD : Integrable (fun t => s t * D t ^ 2) ν := self_pair_integrable a ha (cs.mul (hD.pow 2))
  have iX : Integrable (fun t => D t ^ 2 / s t) ν := self_oc_inverse a ha (hD.pow 2)
  have iY : Integrable (fun t => f t ^ 2 / s t) ν := self_oc_inverse a ha (hf.pow 2)
  let G := fun t => D t ^ 2 / s t + 12 * (f t ^ 2 / s t)
  let P := fun t => C * f t ^ 2 + L * (t ^ 2 * f t ^ 2)
  have iG : Integrable G ν := iX.add (iY.const_mul 12)
  have iP : Integrable P ν := (i₀.const_mul C).add (i₂.const_mul L)
  have iA : Integrable (fun t => P t + k * G t) ν := iP.add (iG.const_mul k)
  have iB : Integrable (fun t => P t + k * G t + b * D t ^ 2) ν := iA.add (iD.const_mul b)
  have e : F = fun t => P t + k * G t + b * D t ^ 2 + 1.14 * (s t * D t ^ 2) := by
    funext t
    dsimp only [F, selfLLForm, P, G, s]
    ring
  rw [e]
  refine ⟨iB.add (isD.const_mul 1.14), ?_⟩
  rw [integral_add iB (isD.const_mul _), integral_add iA (iD.const_mul _),
    integral_add iP (iG.const_mul _)]
  unfold P G
  rw [integral_add (i₀.const_mul _) (i₂.const_mul _)]
  simp only [integral_const_mul, integral_add iX (iY.const_mul 12)]

end HarmonicMap
