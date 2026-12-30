module

public import HarmonicMap.SixSphere.SelfLZMean
public import HarmonicMap.SixSphere.SelfLXNYB
public import HarmonicMap.SixSphere.SelfLXNYV
public import HarmonicMap.SixSphere.SelfLXNNB
public import HarmonicMap.SixSphere.SelfLXNNV
import Mathlib.Tactic.Linarith

/-!
# The mean bound in row 4 of (EV7)

III.6B.3 and III.6C.2–3 of `main.tex`. Combine the two projections
with the squared angular weights from (6B.4).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The first test of (6B.5) in row 4. -/
theorem self_lz_mean_skew (a : 𝔼) (ha : ‖a‖ = 1)
    {W D : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, Real.sqrt (1 - t ^ 2) * W t ∂ν) = 0 →
    1 / 60 * selfLZMean ν (selfLZEntry 1 0 4 0 5 0 10 0 W D) +
      0.30 * selfLZMean ν (selfLZEntry 1 0 (-1) 0 0 0 0 0 W D) ≤
      184 * (∫ t, W t ^ 2 ∂ν) := by
  intro ν h₀
  have h₁ := self_lz_mean a ha hw hD hd 1 0 4 0 5 0 10 0
    408 (-862) 44500 20500 h₀ (self_lx_ny_b a ha) (self_lx_ny_v a ha)
  have h₂ := self_lz_mean a ha hw hD hd 1 0 (-1) 0 0 0 0 0
    (-128) 218 7200 1400 h₀ (self_lx_nn_b a ha) (self_lx_nn_v a ha)
  have hm : 0 ≤ ∫ t, W t ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  linarith only [h₁, h₂, hm]

end HarmonicMap
