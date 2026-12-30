module

public import HarmonicMap.SixSphere.SelfOCGround
public import HarmonicMap.SixSphere.SelfECRadial
public import HarmonicMap.SixSphere.SelfSignedLaw
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The degree-two ground state in the signed height law

III.5D.2 of `main.tex`. Carry the odd radial identity into the
height law, including integrability of both weighted energies.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A continuous numerator over squared radius is integrable in the height law. -/
theorem self_oc_inverse (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) :
    Integrable (fun t => F t / (1 - t ^ 2)) ((μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))) := by
  refine (self_ec_radial a ha 1 0 hF).congr (Filter.Eventually.of_forall fun t => ?_)
  change (1 / (1 - t ^ 2) + 0) * F t = _
  ring

/-- The inverse squared radius cancels one of the two powers in the density. -/
theorem self_oc_density (a : 𝔼) (ha : ‖a‖ = 1) (F : ℝ → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, F t / (1 - t ^ 2) ∂ν) =
      15 / 16 * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * F t := by
  intro ν
  unfold ν
  rw [self_signed_law a ha, self_signed_density]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  by_cases h : 1 - t ^ 2 = 0
  · simp [h]
  field_simp

/-- The exact excess above round eigenvalue 24 on a radially odd quadratic. -/
theorem self_oc_height (a : 𝔼) (ha : ‖a‖ = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let R := fun t => D t - (1 / t) • f t + (3 * t) • f t
    let F := fun t => (‖D t‖ ^ 2 + (12 - 24 * s t) * ‖f t‖ ^ 2) / s t
    let L := fun t => ‖R t‖ ^ 2 / s t
    Integrable F ν ∧ Integrable L ν ∧ (∫ t, L t ∂ν) = ∫ t, F t ∂ν := by
  intro ν s R F L
  let M := fun t => ‖D t‖ ^ 2 + (12 - 24 * s t) * ‖f t‖ ^ 2
  let Q := fun t => D t - dslope f 0 t + (3 * t) • f t
  obtain ⟨cQ, he⟩ := self_oc_ground 2 hf hD h₀ hd
  norm_num at cQ he
  have hL : L =ᵐ[ν] fun t => ‖Q t‖ ^ 2 / s t := by
    filter_upwards [self_pair_ae a ha] with t ht
    unfold L R Q
    rw [dslope_of_ne f ht, slope_def_module, h₀, sub_zero, sub_zero, one_div]
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cM : ContinuousOn M (Icc (-1) 1) :=
    (hD.norm.pow 2).add ((continuousOn_const.sub (continuousOn_const.mul cs)).mul
      (hf.norm.pow 2))
  have iF : Integrable F ν := self_oc_inverse a ha cM
  have iL : Integrable (fun t => ‖Q t‖ ^ 2 / s t) ν := self_oc_inverse a ha (cQ.norm.pow 2)
  refine ⟨iF, iL.congr hL.symm, ?_⟩
  rw [integral_congr_ae hL]
  symm
  rw [← sub_eq_zero, ← integral_sub iF iL]
  change (∫ t, M t / s t - ‖Q t‖ ^ 2 / s t ∂ν) = 0
  simp_rw [← sub_div]
  rw [self_oc_density a ha (fun t => M t - ‖Q t‖ ^ 2)]
  exact mul_eq_zero_of_right _ he

end HarmonicMap
