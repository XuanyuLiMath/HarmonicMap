module

public import HarmonicMap.SixSphere.SelfNRThreeInputs
public import HarmonicMap.SixSphere.SelfNRThree
public import HarmonicMap.SixSphere.SelfNWPack

/-!
# The degree 3 matrix products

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

/-- The signed matrix pair at degree 3 from the original shift intervals. -/
theorem self_nw_three (S : 𝕄) (b v : 𝔽)
    {x : 𝓡} {y : ℝ} {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    {r₁ r₂ a₁ a₂ b₁ b₂ n₁ n₂ d₁ d₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (hr₁ : selfNFWithin r₁ 281.73 282.13 871.69 872.09 (-394.92) (-394.52))
    (hr₂ : selfNFWithin r₂ 163.36 163.76 (-2185.55) (-2185.15) 631.72 632.12)
    (ha₁ : selfNFWithin a₁ 59.56 59.96 15.67 16.07 126.69 127.09)
    (ha₂ : selfNFWithin a₂ 9.17 9.57 (-69.9) (-69.5) 103.97 104.37)
    (hb₁ : selfNFWithin b₁ 129.19 129.59 13.85 14.25 21.69 22.09)
    (hb₂ : selfNFWithin b₂ 88.02 88.42 742.15 742.55 (-319.65) (-319.25))
    (hn₁ : selfNFWithin n₁ 204.34 204.74 443.19 443.59 (-216.39) (-215.99))
    (hn₂ : selfNFWithin n₂ 136.51 136.91 (-617.11) (-616.71) 95.82 96.22)
    (hd₁ : selfNFWithin d₁ 83.18 83.58 16.45 16.85 93.21 93.61)
    (hd₂ : selfNFWithin d₂ 34.62 35.02 210.97 211.37 (-40.48) (-40.08))
    (hx : selfNFWithin x (-7.9) (-6.9) 25.96 26.96 18 19)
    (hy : y ∈ Icc 51.16 52.16) :
    selfNWRow selfNWThree S b v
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
    self_nr_three_inputs hg hr₁ hr₂ ha₁ ha₂ hb₁ hb₂ hn₁ hn₂ hd₁ hd₂
  apply self_nw_pack
  exact self_nr_three hx hy hR hU hA hB hN hV hD

end HarmonicMap
