module

public import HarmonicMap.SixSphere.SelfCylMeridian
public import HarmonicMap.Defs.SelfCyl
public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.Sphere.Measure
import Mathlib.Tactic.Linarith

/-!
# The projected profiles of a smooth scalar field

III.2A.1 and III.4E.3 of `main.tex`. A single choice of
round and angular representatives works in every harmonic degree.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Smooth scalar restriction with common representatives for every angular projection. -/
theorem self_cyl_field {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let D := fun i z => harmonicProj 5 i (fun η => fderiv ℝ (homExt y) (F z η) a)
    ∃ (φ : 𝓛) (U : ℝ → 𝓗), ⇑φ =ᵐ[μ] (fun ξ : 𝕊 => y ξ) ∧ selfCylProfile e φ U ∧
      ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, V i t = (sphericalHarmonic 5 i).starProjection (U t)) ∧
        ContinuousOn (V i) (Icc (-1) 1) ∧ ContinuousOn (D i) (Icc (-1) 1) ∧
        ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (V i) ((1 - t ^ 2)⁻¹ • D i t) t := by
  intro I
  obtain ⟨B, hB, h, -⟩ := self_angular_frame e
  rw [← show ⇑B = I from funext hB]
  intro a F V D
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hU (t : ℝ) : ∃ v : 𝓗, t ∈ Icc (-1 : ℝ) 1 → ⇑v =ᵐ[σ] fun η => y (F t η) := by
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · have hs : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hr : Real.sqrt (1 - t ^ 2) ^ 2 + t ^ 2 = 1 := by
        rw [Real.sq_sqrt hs, sub_add_cancel]
      have hc := (self_cyl_smooth hy B a h ha _ _ hr).1
      have hm := memLp_sphere_of_continuousOn_homExt 5 _ hc.continuousOn
      exact ⟨hm.toLp _, fun _ => hm.coeFn_toLp⟩
    exact ⟨0, fun ht' => (ht ht').elim⟩
  choose U hu using hU
  have hm := memLp_sphere_of_continuousOn_homExt 6 y hy.continuousOn
  refine ⟨hm.toLp _, U, hm.coeFn_toLp, ⟨y, hy, hm.coeFn_toLp, ?_⟩, fun i => ?_⟩
  · intro t ht
    simpa only [F, hB] using hu t ht
  · exact ⟨fun t ht => harmonicProj_of_ae_eq (hu t ht).symm, (self_cyl_meridian hy B a h ha i).2⟩

end HarmonicMap
