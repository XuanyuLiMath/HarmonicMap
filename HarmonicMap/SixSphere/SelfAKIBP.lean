module

public import HarmonicMap.SixSphere.SelfAKBoundary
public import HarmonicMap.SixSphere.SelfAKDerivative
import Mathlib.Tactic.Linarith

/-!
# The radial derivative square for odd coefficients

III.5A.2 of `main.tex`. Integrate on both sides of the equator using the
continuous representative there. The height law gives no atom at zero.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The full derivative identity preceding (AK1), including integrability of the square. -/
theorem self_ak_ibp (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1)) (h₀ : f 0 = 0)
    (hd : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (D z / (1 - z ^ 2)) z) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let B := fun z => selfWRBc + 1.14 * s z
    let ν := fun z => 0.8875 - 0.30 * (1 - r z) ^ 2
    let L := fun z => s z / z + ν z * z
    let P := fun z => selfWRBc * (ν z * (6 - ν z) + (8 - ν z) * (1 - ν z) * s z) +
      1.14 * s z * (ν z * (8 - ν z) + (10 - ν z) * (1 - ν z) * s z) +
      B z * r z * z ^ 2 * (0.60 * (1 - r z))
    let U := fun z => B z * D z ^ 2
    let V := fun z => P z * f z ^ 2
    let W := fun z => B z * (D z - L z * f z) ^ 2
    Integrable U ρ ∧ Integrable V ρ ∧ Integrable W ρ ∧
      (∫ z, U z ∂ρ) = (∫ z, W z ∂ρ) + (∫ z, V z ∂ρ) := by
  intro ρ s r B ν L P U V W
  let F := fun z => s z ^ 3 * B z * L z * f z ^ 2
  obtain ⟨cF, hl, hr, cU, cV, W', cW, hW⟩ := self_ak_boundary hf hD h₀ hd
  have he : W' =ᵐ[ρ] W := (self_pair_ae a ha).mono fun z hz => hW z hz
  have iU : Integrable U ρ := self_pair_integrable a ha cU
  have iV : Integrable V ρ := self_pair_integrable a ha cV
  have iW : Integrable W' ρ := self_pair_integrable a ha cW
  have h : (∫ z, U z - W' z - V z ∂ρ) = 0 := by
    refine self_ak_primitive a ha (F := F) (G := fun z => U z - W' z - V z)
      cF hl hr ((cU.sub cW).sub cV) ?_
    intro z hz hne
    rw [hW z hne]
    exact self_ak_derivative hz hne (hd z hz)
  have i : Integrable (fun z => U z - W' z) ρ := iU.sub iW
  rw [integral_sub i iV, integral_sub iU iW, integral_congr_ae he] at h
  exact ⟨iU, iV, iW.congr he, by linarith only [h]⟩

end HarmonicMap
