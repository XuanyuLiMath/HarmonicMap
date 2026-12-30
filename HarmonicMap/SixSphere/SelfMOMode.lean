module

public import HarmonicMap.Defs.SelfMO
public import HarmonicMap.SixSphere.SelfMGMatrix
import Mathlib.Tactic.Ring

/-!
# Integration in the three orthogonal summands

III.6B.4 of `main.tex`. Integration against a scalar mode preserves symmetry,
zero trace and skew symmetry of the two matrix profiles.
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

/-- The third, fifth and first coefficients split by the same formula as the profile. -/
theorem self_mo_mode (a : 𝔼) (ha : ‖a‖ = 1)
    {h : ℝ → ℝ} {S N A : ℝ → 𝕄} (hh : ContinuousOn h (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (hS : ∀ z, (S z)ᵀ = S z) (hz : ∀ z, (S z).trace = 0) (hN : ∀ z, (N z)ᵀ = -N z)
    {F : ℝ → ℝ} (hf : Continuous F) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let u := ∫ t, F t * h t ∂ν
    let V := selfMOMode ν F S
    let W := selfMOMode ν F N
    (∀ᵐ t ∂ν, A t = selfMOJoin (h t) (S t) (N t)) →
      Vᵀ = V ∧ V.trace = 0 ∧ Wᵀ = -W ∧ selfMOMode ν F A = selfMOJoin u V W := by
  intro ν u V W he
  have iS (i j) : Integrable (fun t => F t * S t i j) ν :=
    self_pair_integrable a ha (hf.continuousOn.mul (self_le_mat_entry hs i j))
  have iN (i j) : Integrable (fun t => F t * N t i j) ν :=
    self_pair_integrable a ha (hf.continuousOn.mul (self_le_mat_entry hn i j))
  have ih : Integrable (fun t => F t * h t) ν :=
    self_pair_integrable a ha (hf.continuousOn.mul hh)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    change (∫ t, F t * S t j i ∂ν) = ∫ t, F t * S t i j ∂ν
    exact integral_congr_ae (ae_of_all _ fun t =>
      congrArg (fun M : 𝕄 => F t * M i j) (hS t))
  · change (∑ i, ∫ t, F t * S t i i ∂ν) = 0
    rw [← integral_finsetSum _ (fun i _ => iS i i)]
    have e (t : ℝ) : (∑ i, F t * S t i i) = 0 := by
      rw [← Finset.mul_sum]
      change F t * (S t).trace = 0
      rw [hz, mul_zero]
    simp only [e, integral_zero]
  · ext i j
    change (∫ t, F t * N t j i ∂ν) = -(∫ t, F t * N t i j ∂ν)
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change F t * N t j i = -(F t * N t i j)
    rw [← mul_neg]
    exact congrArg (fun M : 𝕄 => F t * M i j) (hN t)
  · ext i j
    let c := (1 : 𝕄) i j / Real.sqrt 6
    have ih' := ih.mul_const c
    change (∫ t, F t * A t i j ∂ν) = u / Real.sqrt 6 * (1 : 𝕄) i j + V i j + W i j
    rw [show u / Real.sqrt 6 * (1 : 𝕄) i j = u * c by unfold c; ring]
    change _ = (∫ t, F t * h t ∂ν) * c + (∫ t, F t * S t i j ∂ν) +
      (∫ t, F t * N t i j ∂ν)
    have hsum : Integrable (fun t => F t * h t * c + F t * S t i j) ν := ih'.add (iS i j)
    rw [← integral_mul_const, ← integral_add ih' (iS i j),
      ← integral_add hsum (iN i j)]
    refine integral_congr_ae ?_
    filter_upwards [he] with t ht
    rw [ht]
    change F t * (h t / Real.sqrt 6 * (1 : 𝕄) i j + S t i j + N t i j) = _
    unfold c
    ring

end HarmonicMap
