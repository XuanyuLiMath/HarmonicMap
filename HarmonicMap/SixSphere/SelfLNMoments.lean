module

public import HarmonicMap.Defs.SelfLK
public import HarmonicMap.SixSphere.SelfWRFiveIntegral
import HarmonicMap.SixSphere.SelfLKProjection
import HarmonicMap.SixSphere.SelfZonalOrtho
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two radius moments in the low block

III.6B.2 and III.7B.1 of `main.tex`. Evaluate the two moments following
(FI1) by integrating the normalized quadratic and its square against
the radius.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Exact values of the constant and degree-two coefficients of the radius times Q. -/
theorem self_ln_moments (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M := 75 * Real.pi / 256
    selfLKZero ν = -M * Real.sqrt 147 / 112 ∧ selfLKTwo ν = 0.815625 * M := by
  intro ν M
  have hc := (self_zonal_continuous 2).continuousOn (s := Set.Icc (-1) 1)
  have h₂ : selfZonalCoeff ν (selfZonal 2) 2 = 1 := self_zonal_ortho a ha 2 2
  have hq : (∫ t, (t ^ 2 - 1 / 7) * selfZonal 2 t ∂ν) = selfWRC 0 := by
    have h := (self_wr_low a ha hc).2.1
    rw [h₂] at h
    unfold ν
    linarith only [h]
  have hscale : 147 / 4 * selfWRC 0 = Real.sqrt 147 / 2 := by
    rw [self_lk_c]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hQ (t : ℝ) : selfZonal 2 t = Real.sqrt 147 / 2 * (t ^ 2 - 1 / 7) := by
    have h : selfLEProj ν (selfZonal 2) t = selfZonalCoeff ν (selfZonal 2) 0 +
        selfZonalCoeff ν (selfZonal 2) 2 * selfZonal 2 t := self_lk_proj a ha hc t
    rw [selfLEProj, (self_zonal_low ν (selfZonal 2)).1, h₂, hq] at h
    rw [← hscale]
    linarith only [h]
  constructor
  · refine Eq.trans ?_ ((self_wr_five_integral a ha (-Real.sqrt 147 / 14)
      (Real.sqrt 147 / 2) 0 1 0).trans (by unfold M; ring))
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [hQ]
    ring
  · refine Eq.trans ?_ ((self_wr_five_integral a ha (3 / 4) (-21 / 2)
      (147 / 4) 1 0).trans (by unfold M; norm_num; ring))
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [hQ, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring

end HarmonicMap
