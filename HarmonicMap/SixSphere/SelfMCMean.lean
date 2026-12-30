module

public import HarmonicMap.SixSphere.SelfMCMatrix
public import HarmonicMap.SixSphere.SelfMCPrice
public import HarmonicMap.SixSphere.SelfLUMean
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The projected four-row price

III.6B.3 of `main.tex`. The projection on the radial
constants commutes with every coordinate of the input.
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

private theorem mc_mean (a : 𝔼) (ha : ‖a‖ = 1) {X : ℝ → 𝓧}
    (hx : ContinuousOn X (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, X t ∂ν) =
      ((∫ t, (X t).1 ∂ν),
        (∫ t, (X t).2.1 ∂ν),
        (∫ t, (X t).2.2.1 ∂ν),
        (∫ t, (X t).2.2.2.1 ∂ν),
        (∫ t, (X t).2.2.2.2.1 ∂ν),
        (∫ t, (X t).2.2.2.2.2 ∂ν)) := by
  intro ν
  rw [← integral_pair (self_xo_integrable a ha hx.snd.snd.snd.snd.fst)
      (self_xo_integrable a ha hx.snd.snd.snd.snd.snd),
      ← integral_pair (self_xo_integrable a ha hx.snd.snd.snd.fst)
        (self_xo_integrable a ha hx.snd.snd.snd.snd),
      ← integral_pair (self_xo_integrable a ha hx.snd.snd.fst)
        (self_xo_integrable a ha hx.snd.snd.snd),
      ← integral_pair (self_xo_integrable a ha hx.snd.fst)
        (self_xo_integrable a ha hx.snd.snd),
      ← integral_pair (self_xo_integrable a ha hx.fst)
        (self_xo_integrable a ha hx.snd)]

/-- Projected form of the angular estimate, expressed with scalar tests. -/
theorem self_mc_mean (a : 𝔼) (ha : ‖a‖ = 1) (w y z n : ℝ)
    (X : ℝ → ℝ → ℝ → 𝓧)
    (hx : ContinuousOn (X 1 0) (Icc (-1) 1)) (hy : ContinuousOn (X 0 1) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMCRows (selfLZMean ν) w y z n X =
      selfLUPair w y z n (∫ t, X 1 0 t ∂ν) (∫ t, X 0 1 t ∂ν) := by
  intro ν
  unfold selfMCRows
  rw [self_mc_matrix_mean a ha (X := fun B V t => (X B V t).2.1)
    hx.snd.fst hy.snd.fst]
  rw [self_mc_matrix_mean a ha (X := fun B V t => (X B V t).2.2.1)
    hx.snd.snd.fst hy.snd.snd.fst]
  rw [self_mc_matrix_mean a ha (X := fun B V t => (X B V t).2.2.2.1)
    hx.snd.snd.snd.fst hy.snd.snd.snd.fst]
  rw [self_mc_matrix_mean a ha (X := fun B V t => (X B V t).2.2.2.2.1)
    hx.snd.snd.snd.snd.fst hy.snd.snd.snd.snd.fst]
  rw [self_mc_matrix_mean a ha (X := fun B V t => (X B V t).2.2.2.2.2)
    hx.snd.snd.snd.snd.snd hy.snd.snd.snd.snd.snd]
  rw [mc_mean a ha hx, mc_mean a ha hy]
  exact self_mc_price w y z n _ _ _ _ _ _ _ _ _ _ _ _

end HarmonicMap
