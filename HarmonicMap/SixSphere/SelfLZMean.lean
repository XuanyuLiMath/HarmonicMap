module

public import HarmonicMap.Defs.SelfLZ
public import HarmonicMap.SixSphere.SelfLXProjection
import Mathlib.Tactic.Linarith

/-!
# The two directions of a projected radial entry

III.6B.3 and III.6C.2–3 of `main.tex`. The constants in the two columns
are divided by 20 and 280 respectively.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Project both directions off a multiple of the radius before applying Cauchy. -/
theorem self_lz_mean (a : 𝔼) (ha : ‖a‖ = 1)
    {W D : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t)
    (i j k l m n d e b v H K : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, r t * W t ∂ν) = 0 →
    (∫ t, (selfLWJ i j k l m n d e 1 0 (r t) - b * r t) ^ 2 ∂ν) ≤ H →
    (∫ t, (selfLWJ i j k l m n d e 0 1 (r t) - v * r t) ^ 2 ∂ν) ≤ K →
    selfLZMean ν (selfLZEntry i j k l m n d e W D) ≤
      (H / 20 + K / 280) * ∫ t, W t ^ 2 ∂ν := by
  intro ν r h₀ h₁ h₂
  let A := selfLZEntry i j k l m n d e W D
  have hb : (∫ t, A 1 0 t ∂ν) ^ 2 ≤ H * (∫ t, W t ^ 2 ∂ν) :=
    self_lx_entry a ha i j k l m n d e 1 0 b H hw hD hd h₀ h₁
  have hv : (∫ t, A 0 1 t ∂ν) ^ 2 ≤ K * (∫ t, W t ^ 2 ∂ν) :=
    self_lx_entry a ha i j k l m n d e 0 1 v K hw hD hd h₀ h₂
  change (∫ t, A 1 0 t ∂ν) ^ 2 / 20 + (∫ t, A 0 1 t ∂ν) ^ 2 / 280 ≤ _
  linarith only [hb, hv]

end HarmonicMap
