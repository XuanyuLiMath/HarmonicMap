module

public import HarmonicMap.SixSphere.SelfLEWeighted
import HarmonicMap.SixSphere.SelfGapEvenMean
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The common even energy bound

III.6B.1 of `main.tex`, (6B.1). Orthogonality to the radius removes
the mean in (AX6), giving the two estimates used in the weighted bound.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The common comparison (6B.1) for an even profile orthogonal to the radius. -/
theorem self_le_common (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let r := fun t => Real.sqrt (s t)
    let R := fun t => 25 / 9 * ((13 + 6 * x t) ^ 2 / 20 + 256 / 280)
    let B := fun t => 6.3536 + 1.14 * s t
    let L := fun t => 417 - 624 * s t + 26.66 * x t * s t * (9 - 24 * x t)
    let E := (∫ t, B t * D t ^ 2 ∂ν) - 50.2 * (∫ t, W t ^ 2 ∂ν) -
      13.5 * (∫ t, s t * W t ^ 2 ∂ν)
    (∫ t, r t * W t ∂ν) = 0 → 0 ≤ E ∧
      (∫ t, x t * R t * D t ^ 2 ∂ν) ≤ 8.30 * E + ∫ t, L t * W t ^ 2 ∂ν := by
  intro ν x s r R B L E h₀
  let m := (∫ t, r t * W t ∂ν) / (75 * Real.pi / 256)
  have hm : m = 0 := by unfold m; rw [h₀, zero_div]
  obtain ⟨-, hg, hp, -⟩ := self_gap_even a ha hw hD he hd (B := 6.3536) le_rfl
  change 11.856 * (∫ t, s t * (W t - m) ^ 2 ∂ν) ≤ (∫ t, s t * D t ^ 2 ∂ν) at hg
  change (∫ t, (50.2 + 13.5 * s t) * (W t - m) ^ 2 ∂ν) ≤ (∫ t, B t * D t ^ 2 ∂ν) at hp
  simp only [hm, sub_zero] at hg hp
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have i₁ : Integrable (fun t => W t ^ 2) ν := self_pair_integrable a ha (hw.pow 2)
  have i₂ : Integrable (fun t => s t * W t ^ 2) ν :=
    self_pair_integrable a ha (cs.mul (hw.pow 2))
  simp_rw [add_mul, mul_assoc] at hp
  rw [integral_add (i₁.const_mul _) (i₂.const_mul _), integral_const_mul,
    integral_const_mul] at hp
  have hE : 0 ≤ E := by unfold E; linarith only [hp]
  have hder (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt W ((1 - t ^ 2)⁻¹ * D t) t := by
    rw [← div_eq_inv_mul]
    exact hd t ht
  exact ⟨hE, self_le_weighted a ha hw hD hder hE hg⟩

end HarmonicMap
