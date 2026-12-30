module

public import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWFiveProfiles

/-!
# Integrability of the centered vector pairing and its first harmonic

III.4E.2 of `main.tex`, lines 15225–15256. Both terms in the
difference used for the first line of (4C.5) are integrable
against the signed height distribution.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- A continuous height coefficient preserves integrability of both vector pairings. -/
theorem self_wh_vector_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (j : 𝔽) {c : ℝ → ℝ} (hc : Continuous c) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let y := fun z (η : 𝕋) => (⟪U z η, a'⟫ : ℝ)
    let V := fun z => harmonicProj 5 1 (y z)
    let J := fun z => ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η => p z η i)
    let K := fun z => c z * (∫ η : 𝕋, (y z η - ∫ ξ : 𝕋, y z ξ ∂σ) * ⟪p z η, j⟫ ∂σ)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable K ν ∧ Integrable (fun z => c z * ⟪V z, J z⟫) ν := by
  intro B a a' r U p y V J K ν
  obtain ⟨hy, hp⟩ := self_aw_coordinates hu e f
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hk : Integrable K ν :=
    (self_aw_five_profiles a ha hy hp j hc.continuousOn hc.continuousOn).2.1
  have hv : ContinuousOn V (Icc (-1) 1) := (self_aw_projection hu e a' 1).1
  have hj : ContinuousOn J (Icc (-1) 1) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (continuousOn_const (c := j i)).smul (self_aw_projection hu e (f i.castSucc) 1).1
  exact ⟨hk, self_pair_integrable a ha (hc.continuousOn.mul (hv.inner (𝕜 := ℝ) hj))⟩

end HarmonicMap
