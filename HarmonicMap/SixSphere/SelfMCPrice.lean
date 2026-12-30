module

public import HarmonicMap.Defs.SelfMC
import Mathlib.Tactic.Ring

/-!
# Linearity of the four charges

III.6B.3 of `main.tex`. Collect the two input
directions after applying either radial test.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- The angular weights distribute over the sum of the two input prices. -/
theorem self_mc_price (w y z n h S A T N R k S' A' T' N' R' : ℝ) :
    selfMCPrice w y z n (h / 20 + k / 280) (S / 20 + S' / 280)
      (A / 20 + A' / 280) (T / 20 + T' / 280) (N / 20 + N' / 280) (R / 20 + R' / 280) =
      selfMCPrice w y z n h S A T N R / 20 + selfMCPrice w y z n k S' A' T' N' R' / 280 := by
  unfold selfMCPrice
  ring

end HarmonicMap
