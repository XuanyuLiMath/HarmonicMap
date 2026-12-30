module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKMoments
import HarmonicMap.SixSphere.SelfAKAverage
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Integrated cost of the mean in (AK2)

III.5A.3 of `main.tex`. Insert the exact radial moments and use the
upper bound on the radius-weighted trace defect.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The coefficient of the squared mean before absorbing the mixed term. -/
theorem self_ak_mean_cost (a : 𝔼) (ha : ‖a‖ = 1) {p : ℝ} (hp : 0 ≤ p)
    {h : ℝ → ℝ} (ch : ContinuousOn h (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ z, r z * h z ∂ρ) ≤ 0.01865 →
    Integrable (fun z => selfAKMeanTerm (h z) p (r z)) ρ ∧
      10.378 - 4.89 * p - 0.630 * p ^ 2 ≤ ∫ z, selfAKMeanTerm (h z) p (r z) ∂ρ := by
  intro ρ r hh
  let V₀ := fun t => 30.15375 * r t ^ 2 - 3.2385 * r t ^ 4 - 0.14025 * r t ^ 6
  let V := fun t => selfAKV (r t)
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have ir : Integrable r ρ := self_pair_integrable a ha cr.continuousOn
  have ih : Integrable (fun z => r z * h z) ρ :=
    self_pair_integrable a ha (cr.continuousOn.mul ch)
  have i₀ : Integrable V₀ ρ := self_pair_integrable a ha (by unfold V₀; fun_prop)
  have iV : Integrable V ρ := self_pair_integrable a ha (by unfold V selfAKV; fun_prop)
  have i₁ : Integrable (fun z => 39.42 * r z + V z) ρ :=
    (ir.const_mul (39.42 : ℝ)).add iV
  have i₂ : Integrable (fun z => 39.42 * r z + V z + 0.2365 * V₀ z) ρ :=
    i₁.add (i₀.const_mul (0.2365 : ℝ))
  have i₃ := i₂.sub' (ih.const_mul (0.594 * 54 : ℝ))
  have i₄ : Integrable (fun z => 0.784 * r z + 0.002 * V₀ z) ρ :=
    (ir.const_mul (0.784 : ℝ)).add (i₀.const_mul (0.002 : ℝ))
  have i₅ := i₃.sub' (i₄.mul_const (6.364 * p))
  refine ⟨i₅.sub' (ir.const_mul (0.684 * p ^ 2)), ?_⟩
  have hr : (∫ z, r z ∂ρ) = 75 * Real.pi / 256 := by
    simpa only [pow_one, selfWRMoment] using (self_wr_moment a ha 1).1
  have h₀ : (∫ z, V₀ z ∂ρ) = 23.2815 := (self_ak_moments a ha).2.2.1
  have hV : -30.81 < ∫ z, V z ∂ρ := (self_ak_moments a ha).2.2.2
  apply (self_ak_average hp).trans
  change _ ≤ ∫ z, 39.42 * r z + V z + 0.2365 * V₀ z - 0.594 * 54 * (r z * h z) -
    (0.784 * r z + 0.002 * V₀ z) * (6.364 * p) - 0.684 * p ^ 2 * r z ∂ρ
  rw [integral_sub i₅ (ir.const_mul _), integral_sub i₃ (i₄.mul_const _),
    integral_sub i₂ (ih.const_mul _), integral_add i₁ (i₀.const_mul _),
    integral_add (ir.const_mul _) iV, integral_mul_const,
    integral_add (ir.const_mul _) (i₀.const_mul _)]
  simp only [integral_const_mul, hr, h₀]
  linarith only [hh, hV]

end HarmonicMap
