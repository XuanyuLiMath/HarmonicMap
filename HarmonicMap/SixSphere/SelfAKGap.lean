module

public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.SixSphere.SelfGapEvenMean
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-!
# The even gap for matrix profiles

III.5A.3 of `main.tex`. Apply (AX6) to each matrix entry with zero
radius-weighted mean, then sum the inequalities in the Frobenius norm.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The derivative energy covers the weighted matrix mass for the even deviations of (AK2). -/
theorem self_ak_gap_matrix (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → 𝕄}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    (∀ i j, (∫ t, r t * f t i j ∂ρ) = 0) →
    (∫ t, (50.2 + 13.5 * s t) * ‖f t‖ ^ 2 ∂ρ) ≤
      ∫ t, (6.3536 + 1.14 * s t) * ‖D t‖ ^ 2 ∂ρ := by
  intro ρ s r hm
  let e (i j : Fin 6) : 𝕄 →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let C := fun i j => (e i j).toContinuousLinearMap
  have split (w : ℝ → ℝ) (hw : Continuous w) (g : ℝ → 𝕄)
      (hg : ContinuousOn g (Icc (-1) 1)) :
      (∫ t, w t * ‖g t‖ ^ 2 ∂ρ) = ∑ i, ∑ j, ∫ t, w t * g t i j ^ 2 ∂ρ := by
    have hi (i j : Fin 6) : Integrable (fun t => w t * g t i j ^ 2) ρ :=
      self_pair_integrable a ha
        (hw.continuousOn.mul (((C i j).continuous.comp_continuousOn hg).pow 2))
    have hr (i : Fin 6) : Integrable (fun t => ∑ j, w t * g t i j ^ 2) ρ :=
      integrable_finsetSum _ fun j _ => hi i j
    simp only [self_ak_frobenius, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hr i]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
  have cs : Continuous s := by unfold s; fun_prop
  rw [split (fun t => 50.2 + 13.5 * s t) (by fun_prop) f hf,
    split (fun t => 6.3536 + 1.14 * s t) (by fun_prop) D hD]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have cf : ContinuousOn (fun t => f t i j) (Icc (-1) 1) :=
    (C i j).continuous.comp_continuousOn hf
  have cD : ContinuousOn (fun t => D t i j) (Icc (-1) 1) :=
    (C i j).continuous.comp_continuousOn hD
  have h₁ (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun z => f z i j) (D t i j / (1 - t ^ 2)) t := by
    change HasDerivAt (⇑(C i j) ∘ f) (C i j (D t) / (1 - t ^ 2)) t
    rw [div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
    exact (C i j).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have h₂ := (self_gap_even a ha cf cD (fun t ht => by rw [he t ht]) h₁ le_rfl).2.2.1
  unfold r s ρ at hm
  simpa only [hm i j, zero_div, sub_zero] using h₂

end HarmonicMap
