module

public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.SixSphere.SelfXOMoments
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Linarith

/-!
# Orthogonality of the odd strong average to height

III.4D.1 and III.4D.3, `main.tex` lines 14885–14898 and 14986–14996.
The first harmonic in the height direction has no strong coordinates.
Reflection shows that the odd part has the same first moment.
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

/-- The odd part of the strong angular average has zero linear height moment. -/
theorem self_xo_odd_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let p := fun z η => P (u (X z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => ∫ η, p z η ∂σ
    let Fₒ := fun z => (2 : ℝ)⁻¹ • (F z - F (-z))
    (∫ z, z • Fₒ z ∂ν) = 0 := by
  intro B a P X p ν F Fₒ
  let G := fun z : ℝ => z • F z
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cp := (self_aw_coordinates hu e f).2
  have cf : ContinuousOn F (Icc (-1) 1) := self_aw_mean cp
  have hi : Integrable G ν := self_xo_integrable a ha (continuousOn_id.smul cf)
  have hg : (∫ z, G z ∂ν) = 0 := by
    ext k
    let L := fun z => ∫ η, ⟪u (X z η), f k.castSucc⟫ ∂σ
    have hm : (∫ z, z * L z ∂ν) = ⟪firstHarmonic u (e (Fin.last 6)), f k.castSucc⟫ / 7 :=
      (self_xo_moments hu e (f k.castSucc)).2.2
    rw [hA, real_inner_smul_left, f.orthonormal.2 (Fin.castSucc_ne_last k).symm,
      mul_zero, zero_div] at hm
    refine ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hi).symm.trans
      ((integral_congr_ae ?_).trans hm)
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
    have ip : Integrable (p z) σ := integrable_sphere_of_continuous 5 _ (self_aw_slice cp hz')
    have hk : F z k = L z := ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm ip).symm
    exact congrArg (z * ·) hk
  have hr := self_angular_reflect a
  have hj : Integrable (fun z => G (-z)) ν := hr.integrable_comp_of_integrable hi
  have hh : (∫ z, G (-z) ∂ν) = ∫ z, G z ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding G
  have he (z : ℝ) : z • Fₒ z = (2 : ℝ)⁻¹ • (G z + G (-z)) := by
    unfold Fₒ G
    rw [smul_comm, smul_sub, neg_smul, sub_eq_add_neg]
  rw [integral_congr_ae (ae_of_all _ he), integral_smul, integral_add hi hj, hh, hg,
    add_zero, smul_zero]

end HarmonicMap
