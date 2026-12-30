module

public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.SixSphere.SelfZonalIBP
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy after multiplication by height

III.4F.1, (WH4) of `main.tex` lines 15620–15637. The cross term in
the energy of the height multiple gives the weighted derivative of
height times the squared norm. Integration by parts recovers the
coefficient six from the signed height law.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓗" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))

private theorem wh_one_height_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v d : E) (z : ℝ) (hz : 0 < 1 - z ^ 2) :
    let s := 1 - z ^ 2
    let A := (‖d‖ ^ 2 + 5 * ‖v‖ ^ 2) / s
    let H := (‖s • v + z • d‖ ^ 2 + 5 * ‖z • v‖ ^ 2) / s
    s * A = A - H + (s * ‖v‖ ^ 2 + 2 * z * ⟪v, d⟫) := by
  intro s A H
  unfold A H s
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The weighted energy is the difference of the two energies plus the height mass term. -/
theorem self_wh_one_height (a : 𝔼) (ha : ‖a‖ = 1) {V D : ℝ → 𝓗}
    (hv : ContinuousOn V (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hdv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt V ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun z => (‖D z‖ ^ 2 + 5 * ‖V z‖ ^ 2) / (1 - z ^ 2)
    let H := fun z => (‖(1 - z ^ 2) • V z + z • D z‖ ^ 2 + 5 * ‖z • V z‖ ^ 2) / (1 - z ^ 2)
    Integrable A ν → Integrable H ν → Integrable (fun z => (1 - z ^ 2) * A z) ν ∧
      (∫ z, (1 - z ^ 2) * A z ∂ν) = (∫ z, A z ∂ν) - (∫ z, H z ∂ν) +
        6 * ∫ z, ‖z • V z‖ ^ 2 ∂ν := by
  intro ν A H ia ih
  let F := fun z => z * ‖V z‖ ^ 2
  let G := fun z => (1 - z ^ 2) * ‖V z‖ ^ 2 + 2 * z * ⟪V z, D z⟫
  have cf : ContinuousOn F (Icc (-1) 1) := continuousOn_id.mul (hv.norm.pow 2)
  have cg : ContinuousOn G (Icc (-1) 1) :=
    ((continuousOn_const.sub (continuousOn_id.pow 2)).mul (hv.norm.pow 2)).add
      ((continuousOn_const.mul continuousOn_id).mul (hv.inner (𝕜 := ℝ) hd))
  have df (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F (G t / (1 - t ^ 2)) t := by
    have hp : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    refine ((hasDerivAt_id' t).mul (hdv t ht).norm_sq).congr_deriv ?_
    unfold G
    rw [real_inner_smul_right]
    field_simp
  have ig : Integrable G ν := self_pair_integrable a ha cg
  have iF : Integrable (fun z => 6 * z * F z) ν :=
    self_pair_integrable a ha ((continuousOn_const.mul continuousOn_id).mul cf)
  have h := self_zonal_ibp a ha cf cg df
  change (∫ z, G z - 6 * z * F z ∂ν) = 0 at h
  rw [integral_sub ig iF, sub_eq_zero] at h
  have he : (fun z => (1 - z ^ 2) * A z) =ᵐ[ν] fun z => A z - H z + G z := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    exact wh_one_height_point (V z) (D z) z hz
  have iAH : Integrable (fun z => A z - H z) ν := ia.sub ih
  have eq : (fun z => 6 * z * F z) = fun z => 6 * ‖z • V z‖ ^ 2 := by
    funext z
    unfold F
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨(iAH.add ig).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add iAH ig, integral_sub ia ih, h, eq,
    integral_const_mul]

end HarmonicMap
