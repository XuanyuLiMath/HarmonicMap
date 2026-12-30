module

public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.SixSphere.SelfXOMoments
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong angular moments in a fixed direction

III.4D.1 and III.4D.3 of `main.tex`. Pull the angular direction back
through the target frame to identify the constant and centered quadratic
moments of the even strong average.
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

/-- The first two even moments of the strong mean paired with an arbitrary vector. -/
theorem self_xo_strong_moments {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let p := fun z η => P (u (X z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => ∫ η, p z η ∂σ
    let Fₑ := fun z => (2 : ℝ)⁻¹ • (F z + F (-z))
    let m := P (sphereAverage u)
    let b := P ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    ∀ j : 𝔽, (∫ z, ⟪Fₑ z, j⟫ ∂ν) = ⟪m, j⟫ ∧
      14 * (∫ z, (z ^ 2 - 1 / 7) * ⟪Fₑ z, j⟫ ∂ν) = ⟪b, j⟫ := by
  intro B a P X p ν F Fₑ m b j
  obtain ⟨C, -, -, hC⟩ := self_strong_basis f
  have hp (v : 𝔼) : ⟪P v, j⟫ = ⟪v, C j⟫ := by
    rw [← show ⇑C.toContinuousLinearMap.adjoint = P from hC]
    exact ContinuousLinearMap.adjoint_inner_left C.toContinuousLinearMap j v
  let L := fun z => ∫ η, ⟪u (X z η), C j⟫ ∂σ
  let l := fun z => (L z + L (-z)) / 2
  have cp := (self_aw_coordinates hu e f).2
  have hL (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : ⟪F z, j⟫ = L z := by
    have hi : Integrable (p z) σ := integrable_sphere_of_continuous 5 _ (self_aw_slice cp hz)
    unfold F L
    rw [real_inner_comm, ← integral_inner hi]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    exact (real_inner_comm _ _).trans (hp (u (X z η)))
  have he : (fun z => (⟪Fₑ z, j⟫ : ℝ)) =ᵐ[ν] l := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with z hz
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
    have hn : -z ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hz'.2, neg_le.mp hz'.1⟩
    unfold Fₑ l
    rw [real_inner_smul_left, inner_add_left, hL z hz', hL (-z) hn]
    ring
  have h := self_xo_moments hu e (C j)
  have hm : (∫ z, l z ∂ν) = ⟪m, j⟫ := h.1.trans (hp _).symm
  have hb : 14 * (∫ z, (z ^ 2 - 1 / 7) * l z ∂ν) = ⟪b, j⟫ := h.2.1.trans (hp _).symm
  refine ⟨(integral_congr_ae he).trans hm, ?_⟩
  rw [← hb]
  exact congrArg ((14 : ℝ) * ·) (integral_congr_ae (Filter.EventuallyEq.rfl.mul he))

end HarmonicMap
