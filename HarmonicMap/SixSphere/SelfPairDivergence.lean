module

public import HarmonicMap.SixSphere.SelfPairDerivative
import HarmonicMap.SixSphere.SelfAdjacentRadial
import HarmonicMap.SixSphere.SelfPairAlgebra
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# Radial divergence of a paired angular contraction

III.2C.4, `main.tex` lines 11444–11482. For the two coefficient
directions use the affine radial integration rule. The derivative
of the pairing contains one term from each of the two factors.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem pair_polynomial (b v : 𝔽) (t : ℝ) (r s R S : 𝓑) :
    selfPairDiv t (selfPairDOne b v t) (selfPairD b v t) (selfPairP b v t) r s R S =
      (t * (13 + 6 * t ^ 2) * (selfPairI b R s + selfPairI b r S) +
        ((1 - 7 * t ^ 2) * (13 + 6 * t ^ 2) + 2 * t ^ 2 * (1 - t ^ 2) * 6) *
          selfPairI b r s) +
      (t * (16 + 0 * t ^ 2) * (selfPairI v R s + selfPairI v r S) +
        ((1 - 7 * t ^ 2) * (16 + 0 * t ^ 2) + 2 * t ^ 2 * (1 - t ^ 2) * 0) *
          selfPairI v r s) := by
  simp only [selfPairDiv, selfPairDOne, selfPairD, selfPairP, self_pair_sub, self_pair_add,
    self_pair_smul]
  ring

variable {x y X Y : ℝ → 𝓑} (hx : ContinuousOn x (Icc (-1) 1))
    (hy : ContinuousOn y (Icc (-1) 1)) (hX : ContinuousOn X (Icc (-1) 1))
    (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t)

include hx hy hX hY hdx hdy

private theorem pair_scalar_div (a : 𝔼) (ha : ‖a‖ = 1) (b : 𝔽) (l m : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let w := fun t : ℝ => l + m * t ^ 2
    let I := fun t => t * w t * (selfPairI b (X t) (y t) + selfPairI b (x t) (Y t)) +
      ((1 - 7 * t ^ 2) * w t + 2 * t ^ 2 * (1 - t ^ 2) * m) * selfPairI b (x t) (y t)
    Integrable I ν ∧ (∫ t, I t ∂ν) = 0 := by
  have hb : ContinuousOn (fun _ : ℝ => b) (Icc (-1) 1) := continuousOn_const
  exact self_adjacent_radial a ha (self_pair_continuous hb hx hy)
    ((self_pair_continuous hb hX hy).add (self_pair_continuous hb hx hY))
    (fun t ht => self_pair_derivative b (hdx t ht) (hdy t ht)) l m

/-- The radial divergence term of I₁ is integrable with zero integral. -/
theorem self_pair_divergence (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let I := fun t => selfPairDiv t (selfPairDOne b v t) (selfPairD b v t) (selfPairP b v t)
      (x t) (y t) (X t) (Y t)
    Integrable I ν ∧ (∫ t, I t ∂ν) = 0 := by
  intro ν I
  obtain ⟨h₁, h₂⟩ := pair_scalar_div hx hy hX hY hdx hdy a ha b 13 6
  obtain ⟨h₃, h₄⟩ := pair_scalar_div hx hy hX hY hdx hdy a ha v 16 0
  unfold I
  simp_rw [pair_polynomial]
  refine ⟨h₁.add h₃, ?_⟩
  rw [integral_add h₁ h₃, h₂, h₄, add_zero]

end HarmonicMap
