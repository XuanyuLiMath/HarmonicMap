module

public import HarmonicMap.SixSphere.SelfEvenAffine
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The affine test in the six target directions

III.5C.3 of `main.tex`. Compute both vector integrals from the scalar
projected moments and pair with the two constant vectors.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two moments of F needed for the affine test in (SC3). -/
theorem self_sc_moments (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽} {m b : 𝔽}
    (hF : ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    Integrable F ν ∧ Integrable (fun t => s t • F t) ν ∧
    (∫ t, F t ∂ν) = m ∧ (∫ t, s t • F t ∂ν) = (6 / 7 : ℝ) • m - (1 / 14 : ℝ) • b := by
  intro ν s hm hb
  have hi : Integrable F ν := Integrable.of_eval_piLp fun i => self_pair_integrable a ha (hF i)
  have cs : Continuous s := continuous_const.sub (continuous_id.pow 2)
  have hj : Integrable (fun t => s t • F t) ν := by
    refine Integrable.of_eval_piLp fun i => ?_
    exact self_pair_integrable a ha (cs.continuousOn.mul (hF i))
  refine ⟨hi, hj, ?_, ?_⟩
  · ext i
    rw [eval_integral_piLp hi.eval_piLp]
    exact hm i
  · ext i
    rw [eval_integral_piLp hj.eval_piLp]
    have h := (self_even_affine a ha (hF i)).1
    rw [hm i, hb i] at h
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    exact h.trans (by ring)

/-- Exact affine contribution in terms of m and b. -/
theorem self_sc_linear (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽} {m b : 𝔽}
    (hF : ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let v := m + (0.2 : ℝ) • b
    let W := fun t => (214 - 178 * s t) • b + (15 - 251 * s t) • v
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    Integrable (fun t => (⟪F t, W t⟫ : ℝ)) ν ∧
      (∫ t, ⟪F t, W t⟫ ∂ν) = ⟪(214 : ℝ) • b + (15 : ℝ) • v, m⟫ -
        ⟪(178 : ℝ) • b + (251 : ℝ) • v, (6 / 7 : ℝ) • m - (1 / 14 : ℝ) • b⟫ := by
  intro ν s v W hm hb
  let A := (214 : ℝ) • b + (15 : ℝ) • v
  let B := (178 : ℝ) • b + (251 : ℝ) • v
  obtain ⟨hi, hj, h₁, h₂⟩ := self_sc_moments a ha hF hm hb
  have h (t : ℝ) : ⟪F t, W t⟫ = ⟪A, F t⟫ - ⟪B, s t • F t⟫ := by
    rw [real_inner_comm (W t)]
    simp only [A, B, W, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [h]
  refine ⟨(hi.const_inner A).sub (hj.const_inner B), ?_⟩
  rw [integral_sub (hi.const_inner A) (hj.const_inner B),
    integral_inner hi, integral_inner hj, h₁, h₂]

end HarmonicMap
