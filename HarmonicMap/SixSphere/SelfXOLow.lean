module

public import HarmonicMap.SixSphere.SelfXOLowCost
public import HarmonicMap.SixSphere.SelfXOMixedMass
public import HarmonicMap.SixSphere.SelfXOCubicMoment

/-!
# Bounding (4D.1) for the strong radial profiles

III.4D.3 of `main.tex`. Combine the weighted pairing estimate,
the unit cubic identity and the separate even remainder bound.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The signed low products with the costs of (XO), using (4D.2). -/
theorem self_xo_low {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (b v : E) (β Y : ℝ) {α : ℝ} (hl : α ^ 2 ≤ 0.10) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let R := selfWRSixR β Y
    let y := Y / 10
    let m := β + 95 * (y - 0.2 * β)
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let k := 62.5 * (2.175 * β - 1.5 * y)
    let o := ∫ z, selfZonal 3 z • g z ∂ν
    let H := ∫ z, (z * (z ^ 2 - 3 / 7)) • g z ∂ν
    (∫ z, z • g z ∂ν) = 0 → 36 * (∫ z, ‖f z‖ ^ 2 ∂ν) < 0.147 →
    0 ≤ 2 * α * m * (∫ z, z * ⟪f z, g z⟫ ∂ν) + α * ⟪H, (5.25 * m) • b + k • j⟫ +
      14 * y ^ 2 + α ^ 2 * R / (693 * 0.84) * (3.1 * ‖b‖ + 255 * ‖v‖) ^ 2 +
      15.25 * α ^ 2 * R * (∫ z, ‖f z‖ ^ 2 ∂ν) + 0.09 * (∫ z, ‖g z‖ ^ 2 ∂ν) +
      2 * (∫ z, z ^ 2 * ‖g z‖ ^ 2 ∂ν) + (0.84 + 0.38 * σ) * ‖o‖ ^ 2 := by
  intro ν R y m j σ k o H hz hF
  obtain ⟨hf₀, hw, ho, hi⟩ := self_xo_mixed_mass a ha hf hg
  exact self_xo_low_cost b v H o β Y hl hf₀ hF hw ho hi
    (self_xo_cubic_moment a ha hg hz).le

end HarmonicMap
