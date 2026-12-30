module

public import HarmonicMap.SixSphere.SelfWHOneComparison
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-!
# Exact radial integration by parts

III.5A.2 of `main.tex`. Apply the signed comparison on both hemispheres in both
directions. The primitive can fail to be differentiable at the equator.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- With an exact derivative, the comparison has no loss at the equator. -/
theorem self_ak_primitive (a : 𝔼) (ha : ‖a‖ = 1) {F G : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hl : F (-1) = 0) (hr : F 1 = 0)
    (hg : ContinuousOn G (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → HasDerivAt F ((1 - t ^ 2) ^ 2 * G t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, G z ∂ν) = 0 := by
  intro ν
  have hs : ContinuousOn (fun z : ℝ => (1 - z ^ 2) ^ 2) (Icc (-1) 1) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).pow 2
  have hp := self_wh_one_comparison a ha (G := G) hf hl hr (hs.mul hg)
    (fun z hz hn => ⟨_, hd z hz hn, le_rfl⟩)
  have hn := self_wh_one_comparison a ha (F := fun t => -F t) (G := fun t => -G t)
    hf.neg (by rw [hl, neg_zero]) (by rw [hr, neg_zero]) (hs.mul hg.neg)
    (fun z hz hn => ⟨_, (hd z hz hn).neg, by rw [mul_neg]⟩)
  change 0 ≤ ∫ z, -G z ∂ν at hn
  rw [integral_neg] at hn
  exact le_antisymm (neg_nonneg.mp hn) hp

end HarmonicMap
