module

public import HarmonicMap.SixSphere.SelfNRFiveInputs
public import HarmonicMap.SixSphere.SelfNRFive
public import HarmonicMap.SixSphere.SelfNWPack

/-!
# The degree 5 matrix products

III.7B.7–8 of `main.tex`. Combine the intervals on
all seven signed blocks with the low polynomial data.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- The signed matrix pair at degree 5 from the original shift intervals. -/
theorem self_nw_five (S : 𝕄) (b v : 𝔽)
    {x : 𝓡} {y : ℝ} {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    {r₁ r₂ a₁ a₂ b₁ b₂ n₁ n₂ d₁ d₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (hr₁ : selfNFWithin r₁ 53.69 54.09 478.55 478.95 752.71 753.11)
    (hr₂ : selfNFWithin r₂ 37.83 38.23 321.29 321.69 (-2033.77) (-2033.37))
    (ha₁ : selfNFWithin a₁ (-0.53) (-0.13) 67.59 67.99 47.06 47.46)
    (ha₂ : selfNFWithin a₂ (-2.26) (-1.86) (-0.57) (-0.17) (-43.16) (-42.76))
    (hb₁ : selfNFWithin b₁ 21.64 22.04 211.9 212.3 14.4 14.8)
    (hb₂ : selfNFWithin b₂ 12.36 12.76 148.7 149.1 656.6 657)
    (hn₁ : selfNFWithin n₁ 42.07 42.47 355.37 355.77 377.93 378.33)
    (hn₂ : selfNFWithin n₂ 28.24 28.64 258.52 258.92 (-599.33) (-598.93))
    (hd₁ : selfNFWithin d₁ 6.78 7.18 115.8 116.2 37.85 38.25)
    (hd₂ : selfNFWithin d₂ 2.48 2.88 47.6 48 199.46 199.86)
    (hx : selfNFWithin x 23.5 24.5 16.11 17.11 1.52 2.52)
    (hy : y ∈ Icc 2.3 3.3) :
    selfNWRow selfNWFive S b v
      (selfNTRead selfNTUnitR (selfNTR S b v x
          (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ u₁ u₂)
          (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ v₁ v₂)
          (selfNRDots 1 a₁ a₂ j₁ j₂)
          (selfNRDots 1 b₁ b₂ k₁ k₂)))
      (selfNTRead selfNTUnitN (selfNTN S b v y
          (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ u₁ u₂)
          (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ v₁ v₂)
          (selfNRDots 1 d₁ d₂ k₁ k₂))) := by
  obtain ⟨hR, hU, hA, hB, hN, hV, hD⟩ :=
    self_nr_five_inputs hg hr₁ hr₂ ha₁ ha₂ hb₁ hb₂ hn₁ hn₂ hd₁ hd₂
  apply self_nw_pack
  exact self_nr_five hx hy hR hU hA hB hN hV hD

end HarmonicMap
