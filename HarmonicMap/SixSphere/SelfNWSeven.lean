module

public import HarmonicMap.SixSphere.SelfNRSevenInputs
public import HarmonicMap.SixSphere.SelfNRSeven
public import HarmonicMap.SixSphere.SelfNSAbs
public import HarmonicMap.SixSphere.SelfNUMode

/-!
# The degree 7 matrix products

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

/-- The two bounds at degree seven from the original shift intervals. -/
theorem self_nw_seven (S : 𝕄) (b v : 𝔽)
    (hs : Sᵀ = S) (ht : S.trace = 0) (hp : 52 * ‖S‖ / 6.85 ≤ 1)
    {x : 𝓡} {y : ℝ} {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    {r₁ r₂ a₁ a₂ b₁ b₂ n₁ n₂ d₁ d₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (hr₁ : selfNFWithin r₁ 20.739 20.751 132.77 132.82 594.9 595.18)
    (hr₂ : selfNFWithin r₂ 15.166 15.178 94.163 94.213 428.88 429.16)
    (ha₁ : selfNFWithin a₁ 1.1 1.112 1.102 1.152 64.05 64.33)
    (ha₂ : selfNFWithin a₂ (-0.598) (-0.586) (-5.023) (-4.973) (-11.71) (-11.43))
    (hb₁ : selfNFWithin b₁ 8.545 8.557 53.571 53.621 258.06 258.34)
    (hb₂ : selfNFWithin b₂ 5.171 5.183 31.422 31.472 186.46 186.74)
    (hn₁ : selfNFWithin n₁ 15.9 15.912 102.889 102.939 445.11 445.39)
    (hn₂ : selfNFWithin n₂ 11.223 11.235 70.022 70.072 339.8 340.08)
    (hd₁ : selfNFWithin d₁ 3.582 3.594 18.451 18.501 128.49 128.77)
    (hd₂ : selfNFWithin d₂ 1.304 1.316 6.88 6.93 52.31 52.59)
    (hx : selfNFWithin x 4.392 4.452 3.95 4.01 0.839 0.899)
    (hy : y ∈ Icc (-0.92) (-0.86)) :
    ‖selfNTRead selfNTUnitR (selfNTR S b v x
        (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ u₁ u₂)
        (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ v₁ v₂)
        (selfNRDots 1 a₁ a₂ j₁ j₂)
        (selfNRDots 1 b₁ b₂ k₁ k₂))‖ ≤
      selfNUQuad 6 5.9 1.6 ‖b‖ ‖v‖ ∧
    ‖selfNTRead selfNTUnitN (selfNTN S b v y
        (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ u₁ u₂)
        (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ v₁ v₂)
        (selfNRDots 1 d₁ d₂ k₁ k₂))‖ ≤
      selfNUQuad 0.6 3.7 0.75 ‖b‖ ‖v‖ := by
  obtain ⟨hR, hU, hA, hB, hN, hV, hD⟩ :=
    self_nr_seven_inputs hg hr₁ hr₂ ha₁ ha₂ hb₁ hb₂ hn₁ hn₂ hd₁ hd₂
  obtain ⟨hr, hn⟩ := self_nr_seven hx hy hR hN
  obtain ⟨hu, ha, hb, hv, hd⟩ := self_ns_abs hU hA hB hV hD
  exact self_nu_mode S hs ht hp b v hr hn hu ha hb hv hd

end HarmonicMap
