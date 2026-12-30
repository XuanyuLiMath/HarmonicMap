module

public import HarmonicMap.SixSphere.SelfLKCollect
public import HarmonicMap.SixSphere.SelfLKFirst
public import HarmonicMap.SixSphere.SelfLKWeighted
public import HarmonicMap.SixSphere.SelfLKGradient
public import HarmonicMap.SixSphere.SelfLKMoment

/-!
# The scalar form of (EV5)

III.6B.2 of `main.tex`. Combine the tangent potential, both
derivative terms, the ordinary gradient and the last square
from (EV3) before eliminating the mixed entries.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The lower bound (EV5) on each real entry of the angular quadratic. -/
theorem self_lk_five (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    {C L k τ b : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ τ) (hb : 0 ≤ b) (hw : 0 < selfLKW L b) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let H := fun t => f t - selfLEProj ν f t
    let F := selfZonalCoeff ν f
    let m := F 0
    let n := F 2
    let M := ∫ t, H t ^ 2 ∂ν
    let r := fun t => Real.sqrt (s t)
    selfLKBound ν C L k τ b m n M ≤
      C * (∫ t, f t ^ 2 ∂ν) + L * (∫ t, t ^ 2 * f t ^ 2 ∂ν) +
      k * ((∫ t, D t ^ 2 / s t ∂ν) + 12 * (∫ t, f t ^ 2 / s t ∂ν)) +
      b * (∫ t, D t ^ 2 ∂ν) + 1.14 * (∫ t, s t * D t ^ 2 ∂ν) +
      14 * τ * (∫ t, r t * selfZonal 2 t * f t ∂ν) ^ 2 := by
  intro ν s H F m n M r
  obtain ⟨hs, hx, hd'⟩ := self_lk_first a ha hf hD he hd
  exact self_lk_collect ν C L k τ b m n (F 4) (F 6) M _ hk ht hb hw hs
    (self_lk_mass a ha hf) hx (self_lk_gradient a ha hf hD he hd) hd'
    (self_lk_weighted a ha hf hD he hd) (self_lk_moment a ha hf)

end HarmonicMap
