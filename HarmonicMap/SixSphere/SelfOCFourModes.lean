module

public import HarmonicMap.SixSphere.SelfOCFour
public import HarmonicMap.Defs.SelfMode
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The angular-one allocation for the six target coordinates

III.5E.1 of `main.tex`. Replace the divided difference off the equator
and use the Hilbert sum of the six angular coefficient spaces.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem oc_four_explicit (a : 𝔼) (ha : ‖a‖ = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let M := fun t => ‖f t‖ ^ 2
    let K := fun t => D t - (1 / t) • f t + t • f t
    let L₁ := fun t => 5.35 + 2.2 * x t / s t
    let Lh := fun t => 3.5 + 2.4 * x t / s t
    let F := fun t => (‖D t‖ ^ 2 + 5 * M t) / s t
    let G := fun t => L₁ t * (M t - H t) + Lh t * H t +
      0.4 / s t * ‖D t - (1 / t) • f t + (1.75 * t) • f t‖ ^ 2
    let R := fun t => (1.43 + 1.375 * x t / s t) * (M t - H t) +
      (3.28 + 1.175 * x t / s t) * H t + 0.60 / s t * ‖K t‖ ^ 2
    Integrable F ν ∧ Integrable M ν ∧ Integrable G ν ∧ Integrable R ν ∧
      (∫ t, F t ∂ν) = 5.12 * (∫ t, M t ∂ν) + (∫ t, G t ∂ν) + ∫ t, R t ∂ν := by
  intro ν x s M K L₁ Lh F G R
  let U := fun t => D t - s t • dslope f 0 t
  let G' := fun t => L₁ t * (M t - H t) + Lh t * H t +
    0.4 / s t * ‖U t + (0.75 * t) • f t‖ ^ 2
  let R' := fun t => (1.43 + 1.375 * x t / s t) * (M t - H t) +
    (3.28 + 1.175 * x t / s t) * H t + 0.60 / s t * ‖U t‖ ^ 2
  obtain ⟨iF, iM, iG, iR, he⟩ : Integrable F ν ∧ Integrable M ν ∧
      Integrable G' ν ∧ Integrable R' ν ∧
      (∫ t, F t ∂ν) = 5.12 * (∫ t, M t ∂ν) + (∫ t, G' t ∂ν) + ∫ t, R' t ∂ν :=
    self_oc_four a ha hf hD h₀ hd hH
  have hK : U =ᵐ[ν] K := by
    filter_upwards [self_pair_ae a ha] with t ht
    unfold U K
    rw [dslope_of_ne f ht, slope_def_module, h₀, sub_zero, sub_zero, smul_smul,
      show s t * t⁻¹ = 1 / t - t by
        unfold s x
        rw [one_div, sub_mul, one_mul, sq, mul_assoc, mul_inv_cancel₀ ht, mul_one],
      sub_smul]
    abel
  have hG : G' =ᵐ[ν] G := by
    filter_upwards [hK] with t ht
    have h : U t + (0.75 * t) • f t = D t - (1 / t) • f t + (1.75 * t) • f t := by
      rw [ht]
      unfold K
      rw [show 1.75 * t = t + 0.75 * t by ring, add_smul, add_assoc]
    unfold G' G
    rw [h]
  have hR : R' =ᵐ[ν] R := by
    filter_upwards [hK] with t ht
    unfold R' R
    rw [ht]
  rw [integral_congr_ae hG, integral_congr_ae hR] at he
  exact ⟨iF, iM, iG.congr hG, iR.congr hR, he⟩

/-- The two parts of (OC4) with each angular mass written as a sum of six squares. -/
theorem self_oc_four_modes (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → 𝓑}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let M := fun t => ∑ k, ‖f t k‖ ^ 2
    let K := fun t => D t - (1 / t) • f t + t • f t
    let L₁ := fun t => 5.35 + 2.2 * x t / s t
    let Lh := fun t => 3.5 + 2.4 * x t / s t
    let F := fun t => ((∑ k, ‖D t k‖ ^ 2) + 5 * M t) / s t
    let G := fun t => L₁ t * (M t - H t) + Lh t * H t +
      0.4 / s t * (∑ k, ‖(D t - (1 / t) • f t + (1.75 * t) • f t) k‖ ^ 2)
    let R := fun t => (1.43 + 1.375 * x t / s t) * (M t - H t) +
      (3.28 + 1.175 * x t / s t) * H t + 0.60 / s t * (∑ k, ‖K t k‖ ^ 2)
    Integrable F ν ∧ Integrable M ν ∧ Integrable G ν ∧ Integrable R ν ∧
      (∫ t, F t ∂ν) = 5.12 * (∫ t, M t ∂ν) + (∫ t, G t ∂ν) + ∫ t, R t ∂ν := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => 𝓛)).symm.toContinuousLinearMap
  have hz : (L ∘ f) 0 = 0 := by rw [Function.comp_apply, h₀, map_zero]
  have dx (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (L ∘ f) ((1 - t ^ 2)⁻¹ • (L ∘ D) t) t :=
    (L.hasFDerivAt.comp_hasDerivAt t (hd t ht)).congr_deriv (map_smul L _ _)
  have h := oc_four_explicit a ha (L.continuous.comp_continuousOn hf)
    (L.continuous.comp_continuousOn hD) hz dx hH
  have hn (v : 𝓑) : ‖L v‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ (L v)
  simpa only [Function.comp_apply, ← map_smul, ← map_sub, ← map_add, hn] using h

end HarmonicMap
