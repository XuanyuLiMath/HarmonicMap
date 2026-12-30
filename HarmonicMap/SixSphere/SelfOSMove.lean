module

public import HarmonicMap.Defs.SelfOSMove
public import HarmonicMap.SixSphere.SelfOCFourIdentity
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-!
# Shifting the odd first-mode derivative

III.5F.1 of `main.tex`. For each matrix entry both shifted forms
integrate to the same angular-one energy.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_move_form (a : 𝔼) (ha : ‖a‖ = 1) {f F : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1))
    (hf₀ : f 0 = 0) (df : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (F t / (1 - t ^ 2)) t)
    (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let W := fun t => selfOSForm c t (f t) (F t)
    Integrable W ν ∧ (∫ t, W t ∂ν) = ∫ t, (‖F t‖ ^ 2 + 5 * ‖f t‖ ^ 2) / (1 - t ^ 2) ∂ν := by
  intro ν W
  let s := fun t : ℝ => 1 - t ^ 2
  let R := fun t => F t - s t • dslope f 0 t + (c * t) • f t
  let L := fun t => ‖R t‖ ^ 2 / s t
  let P := fun t => (11 + 3 * c + (5 - 4 * c - c ^ 2) * t ^ 2 / s t) * ‖f t‖ ^ 2
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • F t) t := by
    intro t ht
    rw [smul_eq_mul, ← div_eq_inv_mul]
    exact df t ht
  obtain ⟨-, il, ip, he⟩ := self_oc_four_identity a ha hf hF hf₀ hd c
  have hw : (fun t => L t + P t) =ᵐ[ν] W := by
    filter_upwards [self_pair_ae a ha] with t ht
    have hk : R t = F t - (1 - t ^ 2) / t * f t + c * t * f t := by
      unfold R s
      rw [dslope_of_ne f ht, slope_def_field, hf₀, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul]
      ring
    simp only [L, P, W, selfOSForm, hk, s, Real.norm_eq_abs, sq_abs]
  exact ⟨(il.add ip).congr hw,
    (integral_congr_ae hw.symm).trans ((integral_add il ip).trans he.symm)⟩

/-- Shifting sixty percent of the odd first-mode energy preserves its integral. -/
theorem self_os_move (a : 𝔼) (ha : ‖a‖ = 1)
    {f F : ℝ → 𝕄}
    (hf : ContinuousOn f (Icc (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1))
    (hf₀ : f 0 = 0) (df : ∀ i j, ∀ t ∈ Ioo (-1) 1,
      HasDerivAt (fun u => f u i j) (F t i j / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let W := fun t => selfOSMove t (f t) (F t)
    Integrable W ν ∧ (∫ t, W t ∂ν) = 0 := by
  intro ν W
  let g := fun (i j : Fin 6) t => 0.60 * (selfOSForm 0.5 t (f t i j) (F t i j) -
    selfOSForm 0 t (f t i j) (F t i j))
  have h (i j : Fin 6) : Integrable (g i j) ν ∧ (∫ t, g i j t ∂ν) = 0 := by
    have hentry := os_move_form a ha (f := fun t => f t i j) (F := fun t => F t i j)
      ((continuous_id.matrix_elem i j).comp_continuousOn hf)
      ((continuous_id.matrix_elem i j).comp_continuousOn hF)
      (by rw [hf₀, Matrix.zero_apply]) (df i j)
    obtain ⟨ia, ea⟩ := hentry 0.5
    obtain ⟨ib, eb⟩ := hentry 0
    refine ⟨(ia.sub ib).const_mul 0.60, ?_⟩
    unfold g
    rw [integral_const_mul, integral_sub ia ib, ea, eb, sub_self, mul_zero]
  have hi (i) : Integrable (fun t => ∑ j, g i j t) ν :=
    integrable_finsetSum _ fun j _ => (h i j).1
  change Integrable (fun t => ∑ i, ∑ j, g i j t) ν ∧ (∫ t, ∑ i, ∑ j, g i j t ∂ν) = 0
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h i j).1]
  exact Finset.sum_eq_zero fun j _ => (h i j).2

end HarmonicMap
