module

public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.Defs.SelfWRFour
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfXYOneVariance
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The variance terms of the weak diagonal

III.4G.4 of `main.tex`. The constant part of the diagonal multiplies
the centered angular mass. Reflection reduces the signed difference
of variances in (4C.2) to a single integral.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The two diagonal integrals in the coordinates of the centered weak component. -/
theorem self_ws_variance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y₀ α : ℝ) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let M := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - (∫ η : 𝕋, y t η ∂σ) ^ 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let W := fun z : ℝ => selfWRSixD β Y₀ (z ^ 2)
    let C := fun z : ℝ => selfWRFourC β Y₀ (z ^ 2)
    let k := fun z => 2 * α * z * C z
    let P := fun z => (W z + 2.625 + 2.15) * M z
    let J := fun z => k z * ((M z - M (-z)) / 4)
    let N := ∫ z, (∫ η : 𝕋, (y z η - ∫ ξ : 𝕋, y z ξ ∂σ) ^ 2 ∂σ) ∂ν
    (∫ z, P z ∂ν) = (∫ z, W z * M z ∂ν) + (2.625 + 2.15) * N ∧
      (∫ z, J z ∂ν) = α * (∫ z, z * C z * M z ∂ν) := by
  intro I a b r F w y M ν W C k P J N
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hy : ContinuousOn (Function.uncurry (fun t (η : 𝕋) => y t η)) 𝕂 :=
    (self_aw_coordinates hu e f).1
  have hy₂ : ContinuousOn (Function.uncurry (fun t (η : 𝕋) => y t η ^ 2)) 𝕂 := by
    simp only [sq]
    exact hy.mul hy
  have cm : ContinuousOn M (Icc (-1) 1) :=
    (self_aw_mean hy₂).sub ((self_aw_mean hy).pow 2)
  constructor
  · have hN : N = ∫ z, M z ∂ν := by
      apply integral_congr_ae
      filter_upwards [(self_angular_poles a ha).1] with z hz
      have hz' : z ∈ Icc (-1 : ℝ) 1 :=
        abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le)
      unfold M
      rw [self_xy_one_variance (self_aw_slice hy hz'), add_sub_cancel_left]
    have cw : Continuous W := by unfold W selfWRSixD; fun_prop
    have iw : Integrable (fun z => W z * M z) ν :=
      self_pair_integrable a ha (cw.continuousOn.mul cm)
    rw [hN, ← integral_const_mul, ← integral_add iw ((self_pair_integrable a ha cm).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    unfold P
    ring
  · let T := fun z => α * (z * C z * M z)
    have cc : Continuous C := by unfold C selfWRFourC selfWRFourB; fun_prop
    have it : Integrable T ν := self_pair_integrable a ha (by unfold T; fun_prop)
    have hr : MeasurePreserving (fun z : ℝ => -z) ν ν := self_angular_reflect a
    have ir : Integrable (fun z => T (-z)) ν := hr.integrable_comp_of_integrable it
    have ht : (∫ z, T (-z) ∂ν) = ∫ z, T z ∂ν :=
      hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding T
    have he : ∀ᵐ z ∂ν, 2 * J z = T z + T (-z) := by
      refine ae_of_all _ fun z => ?_
      simp only [J, k, T, C, neg_sq]
      ring
    rw [← integral_const_mul]
    exact (self_pair_mean it ir rfl ht he).2

end HarmonicMap
