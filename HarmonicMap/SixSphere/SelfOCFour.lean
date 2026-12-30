module

public import HarmonicMap.SixSphere.SelfOCFourIdentity
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# The angular-one remainder in (OC4)

III.5E.1 of `main.tex`. Allocate forty percent of the derivative square
to the shifted term in (OC3) and keep the remaining sixty percent in
(OC4). Both potential coefficients have the same sum after allocation.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem oc_four_collect (x s M H U V : ℝ) :
    0.4 * (U / s + (11 + 3 * 0.75 + (5 - 4 * 0.75 - 0.75 ^ 2) * x / s) * M) +
      0.6 * (V / s + (11 + 5 * x / s) * M) - 5.12 * M -
      ((5.35 + 2.2 * x / s) * (M - H) + (3.5 + 2.4 * x / s) * H + 0.4 / s * U) =
      (1.43 + 1.375 * x / s) * (M - H) + (3.28 + 1.175 * x / s) * H +
        0.60 / s * V := by
  ring

/-- Exact allocation of the angular-one energy between (OC3) and (OC4). -/
theorem self_oc_four (a : 𝔼) (ha : ‖a‖ = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let M := fun t => ‖f t‖ ^ 2
    let K := fun t => D t - s t • dslope f 0 t
    let L₁ := fun t => 5.35 + 2.2 * x t / s t
    let Lh := fun t => 3.5 + 2.4 * x t / s t
    let F := fun t => (‖D t‖ ^ 2 + 5 * M t) / s t
    let G := fun t => L₁ t * (M t - H t) + Lh t * H t +
      0.4 / s t * ‖K t + (0.75 * t) • f t‖ ^ 2
    let R := fun t => (1.43 + 1.375 * x t / s t) * (M t - H t) +
      (3.28 + 1.175 * x t / s t) * H t + 0.60 / s t * ‖K t‖ ^ 2
    Integrable F ν ∧ Integrable M ν ∧ Integrable G ν ∧ Integrable R ν ∧
      (∫ t, F t ∂ν) = 5.12 * (∫ t, M t ∂ν) + (∫ t, G t ∂ν) + ∫ t, R t ∂ν := by
  intro ν x s M K L₁ Lh F G R
  let L := fun (c t : ℝ) => ‖K t + (c * t) • f t‖ ^ 2 / s t
  let P := fun (c t : ℝ) => (11 + 3 * c + (5 - 4 * c - c ^ 2) * x t / s t) * M t
  let Q := fun c t => L c t + P c t
  have hq (c : ℝ) : Integrable F ν ∧ Integrable (L c) ν ∧ Integrable (Q c) ν ∧
      (∫ t, Q c t ∂ν) = ∫ t, F t ∂ν := by
    obtain ⟨iF, iL, iP, he⟩ : Integrable F ν ∧ Integrable (L c) ν ∧ Integrable (P c) ν ∧
        (∫ t, F t ∂ν) = (∫ t, L c t ∂ν) + ∫ t, P c t ∂ν :=
      self_oc_four_identity a ha hf hD h₀ hd c
    exact ⟨iF, iL, iL.add iP, (integral_add iL iP).trans he.symm⟩
  obtain ⟨iF, iL, i₁, h₁⟩ := hq 0.75
  obtain ⟨-, -, i₀, h₀'⟩ := hq 0
  have cM : ContinuousOn M (Icc (-1) 1) := hf.norm.pow 2
  have iM : Integrable M ν := self_pair_integrable a ha cM
  have iw (c b : ℝ) {U : ℝ → ℝ} (hU : ContinuousOn U (Icc (-1) 1)) :
      Integrable (fun t => (c + b * x t / s t) * U t) ν := by
    have hi : Integrable (fun t => b * x t * U t / s t) ν :=
      self_oc_inverse a ha ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hU)
    simp_rw [add_mul, div_mul_eq_mul_div]
    exact ((self_pair_integrable a ha hU).const_mul c).add hi
  have iG : Integrable G ν := by
    have hj : Integrable (fun t => 0.4 / s t * ‖K t + (0.75 * t) • f t‖ ^ 2) ν := by
      simp_rw [div_mul_eq_mul_div, mul_div_assoc]
      exact iL.const_mul 0.4
    exact ((iw 5.35 2.2 (cM.sub hH)).add (iw 3.5 2.4 hH)).add hj
  have he : (fun t => 0.4 * Q 0.75 t + 0.6 * Q 0 t - 5.12 * M t - G t) =ᵐ[ν] R := by
    refine ae_of_all _ fun t => ?_
    simp only [Q, L, P, zero_mul, mul_zero, zero_smul, add_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0)]
    exact oc_four_collect (x t) (s t) (M t) (H t) (‖K t + (0.75 * t) • f t‖ ^ 2) (‖K t‖ ^ 2)
  have iQ : Integrable (fun t => 0.4 * Q 0.75 t + 0.6 * Q 0 t) ν :=
    (i₁.const_mul _).add (i₀.const_mul _)
  have iA : Integrable (fun t => 0.4 * Q 0.75 t + 0.6 * Q 0 t - 5.12 * M t) ν :=
    iQ.sub (iM.const_mul _)
  refine ⟨iF, iM, iG, (iA.sub iG).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_sub iA iG, integral_sub iQ (iM.const_mul _),
    integral_add (i₁.const_mul _) (i₀.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, h₁, h₀']
  ring

end HarmonicMap
