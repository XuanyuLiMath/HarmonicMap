module

public import HarmonicMap.SixSphere.SelfOCHeight
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The angular-one square for the odd comparison

III.5E.1 of `main.tex`, before (OC4). The equatorial condition
converts the divided difference in the radial square into the
weighted one. The parameter in this identity can be any real number.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem oc_four_coefficient (c t u v : ℝ) (ht : 0 < 1 - t ^ 2) :
    (u + 5 * v) / (1 - t ^ 2) -
      (u + (c * (c + 4) - (c + 1) * (c + 6) * (1 - t ^ 2)) * v) / (1 - t ^ 2) =
      (11 + 3 * c + (5 - 4 * c - c ^ 2) * t ^ 2 / (1 - t ^ 2)) * v := by
  field_simp
  ring

/-- The angular-one energy splits into a weighted derivative square and a potential. -/
theorem self_oc_four_identity (a : 𝔼) (ha : ‖a‖ = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t)
    (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let R := fun t => D t - s t • dslope f 0 t + (c * t) • f t
    let F := fun t => (‖D t‖ ^ 2 + 5 * ‖f t‖ ^ 2) / s t
    let L := fun t => ‖R t‖ ^ 2 / s t
    let P := fun t => (11 + 3 * c + (5 - 4 * c - c ^ 2) * t ^ 2 / s t) * ‖f t‖ ^ 2
    Integrable F ν ∧ Integrable L ν ∧ Integrable P ν ∧
      (∫ t, F t ∂ν) = (∫ t, L t ∂ν) + ∫ t, P t ∂ν := by
  intro ν s R F L P
  let Q := fun t => D t - dslope f 0 t + ((c + 1) * t) • f t
  let M := fun t => ‖D t‖ ^ 2 + (c * (c + 4) - (c + 1) * (c + 6) * s t) * ‖f t‖ ^ 2
  let G := fun t => M t / s t
  have hR : R = Q := by
    funext t
    have h : t • dslope f 0 t = f t := by
      simpa only [sub_zero] using sub_smul_dslope_of_zero h₀ t
    unfold R s Q
    rw [sub_smul, one_smul, sq, mul_smul, h, add_mul, one_mul, add_smul]
    abel
  obtain ⟨cQ, he⟩ := self_oc_ground c hf hD h₀ hd
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cM : ContinuousOn M (Icc (-1) 1) :=
    (hD.norm.pow 2).add ((continuousOn_const.sub (continuousOn_const.mul cs)).mul
      (hf.norm.pow 2))
  have iG : Integrable G ν := self_oc_inverse a ha cM
  have iF : Integrable F ν := self_oc_inverse a ha
    ((hD.norm.pow 2).add (continuousOn_const.mul (hf.norm.pow 2)))
  have iL : Integrable L ν := by
    unfold L
    rw [hR]
    exact self_oc_inverse a ha (cQ.norm.pow 2)
  have hP : (fun t => F t - G t) =ᵐ[ν] P := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact oc_four_coefficient c t (‖D t‖ ^ 2) (‖f t‖ ^ 2) ht
  have hG : (∫ t, G t ∂ν) = ∫ t, L t ∂ν := by
    rw [← sub_eq_zero, ← integral_sub iG iL]
    unfold L G
    rw [hR]
    simp_rw [← sub_div]
    rw [self_oc_density a ha (fun t => M t - ‖Q t‖ ^ 2)]
    exact mul_eq_zero_of_right _ he
  refine ⟨iF, iL, (iF.sub iG).congr hP, ?_⟩
  rw [← integral_congr_ae hP, integral_sub iF iG, hG, add_sub_cancel]

end HarmonicMap
