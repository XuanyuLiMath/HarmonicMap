module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Topology.Instances.Matrix

/-!
# Vanishing terms in the even first-mode comparison

III.5A.3 of `main.tex`, lines 16608–16628. The radius-weighted mean of
each entry vanishes, so the same holds for every constant matrix pairing
and for the linear terms discarded in the mixed estimate.
-/

open MeasureTheory Metric Matrix Set Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Constant matrix tests and the combined centered term have zero integral in (AK2). -/
theorem self_ak_centered (a : 𝔼) (ha : ‖a‖ = 1) (v : 𝕄) (h₀ p : ℝ)
    {R : ℝ → 𝕄} {H : ℝ → ℝ} (cR : ContinuousOn R (Icc (-1) 1))
    (cH : ContinuousOn H (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∀ i j, (∫ z, r z * R z i j ∂ρ) = 0) → (∫ z, r z * H z ∂ρ) = 0 →
    (∀ A : 𝕄, (∫ z, r z * (A * (R z)ᵀ).trace ∂ρ) = 0) ∧
      Integrable (fun z => selfAKCenteredTerm v (R z) (H z) h₀ p (r z)) ρ ∧
      (∫ z, selfAKCenteredTerm v (R z) (H z) h₀ p (r z) ∂ρ) = 0 := by
  intro ρ r hR hH
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hA (A : 𝕄) : Integrable (fun z => r z * (A * (R z)ᵀ).trace) ρ ∧
      (∫ z, r z * (A * (R z)ᵀ).trace ∂ρ) = 0 := by
    have he (z : ℝ) : r z * (A * (R z)ᵀ).trace = ∑ i, ∑ j, A i j * (r z * R z i j) := by
      simp only [self_ak_pair, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    have hi (i j : Fin 6) : Integrable (fun z => A i j * (r z * R z i j)) ρ := by
      have ce : ContinuousOn (fun z => R z i j) (Icc (-1) 1) :=
        (continuous_id.matrix_elem i j).comp_continuousOn cR
      exact (self_pair_integrable a ha (cr.continuousOn.mul ce)).const_mul _
    have hj (i : Fin 6) : Integrable (fun z => ∑ j, A i j * (r z * R z i j)) ρ :=
      integrable_finsetSum _ fun j _ => hi i j
    simp_rw [he]
    refine ⟨integrable_finsetSum _ fun i _ => hj i, ?_⟩
    rw [integral_finsetSum _ fun i _ => hj i]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    exact sum_eq_zero fun j _ => by rw [integral_const_mul, hR, mul_zero]
  let M := (Real.sqrt 24 / 4) • ((54 : ℝ) • v)
  have i₁ := (hA (v * M)).1.const_mul (1.784 : ℝ)
  have i₂ := (hA v).1.const_mul (54 * h₀ + 1.368 * p ^ 2)
  have irH : Integrable (fun z => r z * H z) ρ :=
    self_pair_integrable a ha (cr.continuousOn.mul cH)
  have i₃ := irH.const_mul (2 * (39.6812 + 0.684 * p ^ 2) * h₀)
  refine ⟨fun A => (hA A).2, (i₁.sub i₂).sub i₃, ?_⟩
  refine (integral_sub (i₁.sub' i₂) i₃).trans ?_
  rw [integral_sub i₁ i₂, integral_const_mul, integral_const_mul,
    integral_const_mul, (hA (v * M)).2, (hA v).2, hH, mul_zero, mul_zero, mul_zero,
    sub_zero, sub_zero]

end HarmonicMap
