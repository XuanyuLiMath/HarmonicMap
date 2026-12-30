module

public import HarmonicMap.Defs.SelfLE
public import HarmonicMap.SixSphere.SelfWRSixEval
public import HarmonicMap.SixSphere.SelfWRLow
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Projection of a column in the even comparison

III.6B.1 of `main.tex`. Projection onto the two even radial modes
preserves the mean and the centered second moment. The squared
residual is the full cost less the cost of the projection.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Each projected coefficient is a polynomial in squared height. -/
theorem self_le_proj_continuous (ν : Measure ℝ) (f : ℝ → ℝ) :
    Continuous (selfLEProj ν f) := by
  unfold selfLEProj
  fun_prop

/-- The squared norm and both moments of the low projection in (EV1). -/
theorem self_le_proj (a : 𝔼) (ha : ‖a‖ = 1) (f : ℝ → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    let m := ∫ t, f t ∂ν
    let b := ∫ t, q t * f t ∂ν
    let P := selfLEProj ν f
    (∫ t, P t ∂ν) = m ∧ (∫ t, q t * P t ∂ν) = b ∧
      (∫ t, P t ^ 2 ∂ν) = m ^ 2 + 147 / 4 * b ^ 2 := by
  intro ν q m b P
  let k := 147 / 4 * b
  let c := m - k / 7
  have hp (t : ℝ) : P t = c + k * t ^ 2 := by
    change m + 147 / 4 * q t * b = _
    unfold c k q
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha c k 0 0 0).trans ?_)
    · exact integral_congr_ae (ae_of_all _ fun t => by rw [hp]; ring)
    · unfold c
      ring
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha (-c / 7) (c - k / 7) k 0 0).trans ?_)
    · exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [hp]; unfold q; ring)
    · unfold k
      ring
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha (c ^ 2) (2 * c * k) (k ^ 2) 0 0).trans ?_)
    · exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [hp]; ring)
    · unfold c k
      ring

/-- Orthogonality and the exact projection credit of (EV1). -/
theorem self_le_residual (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    let P := selfLEProj ν f
    let G := fun t => f t - P t
    (∫ t, G t ∂ν) = 0 ∧ (∫ t, q t * G t ∂ν) = 0 ∧
      (∫ t, G t ^ 2 ∂ν) = (∫ t, f t ^ 2 ∂ν) - ∫ t, P t ^ 2 ∂ν := by
  intro ν q P G
  obtain ⟨h₁, h₂, h₃⟩ := self_le_proj a ha f
  have hp : ContinuousOn P (Icc (-1) 1) := (self_le_proj_continuous ν f).continuousOn
  have hq : ContinuousOn q (Icc (-1) 1) := by unfold q; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · unfold G
    rw [integral_sub (self_pair_integrable a ha hf) (self_pair_integrable a ha hp), h₁, sub_self]
  · unfold G
    simp only [mul_sub]
    have i₁ : Integrable (fun t => q t * f t) ν := self_pair_integrable a ha (hq.mul hf)
    have i₂ : Integrable (fun t => q t * P t) ν := self_pair_integrable a ha (hq.mul hp)
    rw [integral_sub i₁ i₂, h₂, sub_self]
  · obtain ⟨h₀, -, hs, hr⟩ := self_wr_low a ha hf
    rw [h₀, hs] at hr
    rw [h₃]
    refine Eq.trans ?_ (hr.trans ?_)
    · exact integral_congr_ae (ae_of_all _ fun t => by unfold G P selfLEProj; ring)
    · unfold ν
      ring

end HarmonicMap
