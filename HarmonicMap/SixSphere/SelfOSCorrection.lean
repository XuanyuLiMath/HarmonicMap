module

public import HarmonicMap.Defs.SelfOSDiv
public import HarmonicMap.SixSphere.SelfOSIBP
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-!
# Integrated correction for the odd first mode

III.5F.1–2, (5F.2) of `main.tex`. Away from the equator each entry
of the correction agrees with the scalar divergence. Its integral
vanishes before summing the matrix entries.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_correction_entry (a : 𝔼) (ha : ‖a‖ = 1) {f F Q P : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1))
    (hf₀ : f 0 = 0) (df : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (F t / (1 - t ^ 2)) t)
    (dQ : ∀ r, HasDerivAt Q (P r) r) (cP : Continuous P) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let W := fun t => selfOSDiv t (r t) (Q (r t)) (P (r t)) (f t) (F t)
    Integrable W ν ∧ (∫ t, W t ∂ν) = 0 := by
  intro ν r W
  let K := fun t => F t - (1 - t ^ 2) * dslope f 0 t
  let V := fun t => t * Q (r t) * (K t * f t + f t * K t) -
    ((6 - 9 * (1 - t ^ 2)) * Q (r t) - t * (-t * r t * P (r t))) * f t * f t
  obtain ⟨hi, hv⟩ : Integrable V ν ∧ (∫ t, V t ∂ν) = 0 :=
    self_os_ibp a ha hf hF hf₀ df dQ cP
  have he : V =ᵐ[ν] W := by
    filter_upwards [self_pair_ae a ha] with t ht
    have hk : K t = F t - (1 - t ^ 2) / t * f t := by
      unfold K
      rw [dslope_of_ne f ht, slope_def_field, hf₀, sub_zero, sub_zero]
      ring
    simp only [V, W, selfOSDiv, hk]
  exact ⟨hi.congr he, (integral_congr_ae he.symm).trans hv⟩

/-- The correction in (5F.2) integrates to zero for the whole matrix profile. -/
theorem self_os_correction (a : 𝔼) (ha : ‖a‖ = 1)
    {f F : ℝ → 𝕄} {Q P : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1))
    (hf₀ : f 0 = 0) (df : ∀ i j, ∀ t ∈ Ioo (-1) 1,
      HasDerivAt (fun u => f u i j) (F t i j / (1 - t ^ 2)) t)
    (dQ : ∀ r, HasDerivAt Q (P r) r) (cP : Continuous P) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let W := fun t => selfOSCorrection t (r t) (Q (r t)) (P (r t)) (f t) (F t)
    Integrable W ν ∧ (∫ t, W t ∂ν) = 0 := by
  intro ν r W
  let g := fun (i j : Fin 6) t => selfOSDiv t (r t) (Q (r t)) (P (r t)) (f t i j) (F t i j)
  have h (i j : Fin 6) : Integrable (g i j) ν ∧ (∫ t, g i j t ∂ν) = 0 :=
    os_correction_entry a ha (f := fun t => f t i j) (F := fun t => F t i j)
      ((continuous_id.matrix_elem i j).comp_continuousOn hf)
      ((continuous_id.matrix_elem i j).comp_continuousOn hF)
      (by rw [hf₀, Matrix.zero_apply]) (df i j) dQ cP
  have hi (i) : Integrable (fun t => ∑ j, g i j t) ν :=
    integrable_finsetSum _ fun j _ => (h i j).1
  change Integrable (fun t => ∑ i, ∑ j, g i j t) ν ∧ (∫ t, ∑ i, ∑ j, g i j t ∂ν) = 0
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h i j).1]
  exact Finset.sum_eq_zero fun j _ => (h i j).2

end HarmonicMap
