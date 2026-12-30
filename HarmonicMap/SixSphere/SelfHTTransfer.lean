module

public import HarmonicMap.SixSphere.SelfPairDivergence
import HarmonicMap.SixSphere.SelfPairAlgebra
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Integration by parts within the angular tail

III.5B.2 of `main.tex`. Move half of the derivative in (2B.2)
onto the other factor. The signed skew term is written with
the undifferentiated field first.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Exact radial transfer at the level of the two affected terms. -/
theorem self_ht_transfer (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {M : ℝ → 𝔽} {x X : ℝ → 𝓑} (hM : ContinuousOn M (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1)) (hX : ContinuousOn X (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let d := selfPairDOne b v
    let D := selfPairD b v
    let P := selfPairP b v
    let F := fun t => selfPairI (M t + P t - (8 : ℝ) • d t) (x t) (x t) -
      2 * t * selfPairI (D t) (X t) (x t)
    let G := fun t => selfPairI (M t - (5 : ℝ) • d t) (x t) (x t) -
      t * selfModeInteraction 0 (-(D t)) (D t) (x t) (X t)
    Integrable F ν ∧ Integrable G ν ∧ (∫ t, G t ∂ν) = ∫ t, F t ∂ν := by
  intro ν d D P F G
  have hd : ContinuousOn d (Icc (-1) 1) := by unfold d selfPairDOne; fun_prop
  have hD : ContinuousOn D (Icc (-1) 1) := by unfold D selfPairD; fun_prop
  have hP : ContinuousOn P (Icc (-1) 1) := by unfold P selfPairP; fun_prop
  have ht : ContinuousOn (fun t : ℝ => 2 * t) (Icc (-1) 1) :=
    continuousOn_const.mul continuousOn_id
  have hF : Integrable F ν :=
    self_pair_integrable a ha ((self_pair_continuous
      ((hM.add hP).sub (hd.const_smul (8 : ℝ))) hx hx).sub
        (ht.mul (self_pair_continuous hD hX hx)))
  obtain ⟨hi, hz⟩ := self_pair_divergence hx hx hX hX hdx hdx a ha b v
  refine ⟨hF, ?_⟩
  have he : ∀ t, G t = F t + selfPairDiv t (d t) (D t) (P t) (x t) (x t) (X t) (X t) := by
    intro t
    simp only [G, F, selfPairDiv, self_pair_skew, self_pair_sub, self_pair_add, self_pair_smul]
    ring
  rw [funext he]
  exact ⟨hF.add hi, by rw [integral_add hF hi, hz, add_zero]⟩

end HarmonicMap
