module

public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularFrame

/-!
# Regularity of the mixed trial terms

III.4C.2, (4C.4) of `main.tex`. Joint continuity at the poles
is available for the raw transverse derivative, since its tangent
argument is a continuous function of both variables.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- Joint continuity and smoothness of the angular slices. -/
theorem self_aw_four_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let g := fun z (η : 𝕋) => (⟪(η : 𝔽), p z η⟫ : ℝ)
    let y := fun z (η : 𝕋) => (⟪U z η, b⟫ : ℝ)
    let D := fun z (η : 𝕋) =>
      (⟪fderiv ℝ (homExt (U z)) η (p z η - g z η • (η : 𝔽)), b⟫ : ℝ)
    ContinuousOn g.uncurry 𝕂 ∧ ContinuousOn y.uncurry 𝕂 ∧ ContinuousOn D.uncurry 𝕂 ∧
      ∀ z : ℝ, z ^ 2 ≤ 1 → ContDiffOn ℝ ∞ (homExt (U z)) {0}ᶜ := by
  intro B a b r U p g y D
  obtain ⟨hy, hp⟩ := self_aw_coordinates hu e f
  have he : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have hg : ContinuousOn g.uncurry 𝕂 := he.inner hp
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hv := (self_adjacent_continuous hu B' a h ha).2.2
  rw [show ⇑B' = B from funext hB] at hv
  refine ⟨hg, hy, ?_, ?_⟩
  · let v := fun q : ℝ × 𝕋 => p q.1 q.2 - g q.1 q.2 • (q.2 : 𝔽)
    exact (hv v (hp.sub (hg.smul he))).inner (continuousOn_const (c := b))
  · intro z hz
    have hr : r z ^ 2 + z ^ 2 = 1 := by
      unfold r
      rw [Real.sq_sqrt (sub_nonneg.mpr hz), sub_add_cancel]
    unfold U
    rw [← show ⇑B' = B from funext hB]
    exact (self_angular_smooth hu B' a h ha _ z hr).1

end HarmonicMap
