module

public import HarmonicMap.SixSphere.SelfLZMean
public import HarmonicMap.SixSphere.SelfLXRAB
public import HarmonicMap.SixSphere.SelfLXRAV
public import HarmonicMap.SixSphere.SelfLXRNB
public import HarmonicMap.SixSphere.SelfLXRNV
import Mathlib.Tactic.Linarith

/-!
# The mean bound in row 3 of (EV7)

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

/-- The first test of (6B.5) in row 3. -/
theorem self_lz_mean_upper (a : 𝔼) (ha : ‖a‖ = 1)
    {W D : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, Real.sqrt (1 - t ^ 2) * W t ∂ν) = 0 →
    3 / 16 * selfLZMean ν (selfLZEntry 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4) W D) +
      1 / 24 * selfLZMean ν (selfLZEntry 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3) W D) ≤
      96 * (∫ t, W t ^ 2 ∂ν) := by
  intro ν h₀
  have h₁ := self_lz_mean a ha hw hD hd 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4)
    (-127) (-155) 3750 250 h₀ (self_lx_ra_b a ha) (self_lx_ra_v a ha)
  have h₂ := self_lz_mean a ha hw hD hd 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3)
    (-132) 922 17600 8300 h₀ (self_lx_rn_b a ha) (self_lx_rn_v a ha)
  have hm : 0 ≤ ∫ t, W t ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  linarith only [h₁, h₂, hm]

end HarmonicMap
