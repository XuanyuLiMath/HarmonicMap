module

public import HarmonicMap.SixSphere.SelfAdjacentContinuous
public import HarmonicMap.SixSphere.SelfPairProjection
import HarmonicMap.SixSphere.SelfJCMeridian

/-!
# Axial derivatives of the weak angular harmonics

III.4C.2–3, `main.tex` lines 14687–14835. For each angular degree
the profile and its weighted axial derivative extend continuously
to the poles. The derivative on the open interval is obtained by
projecting the axial conformal field.
-/

open Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- Continuity and the meridian derivative of the degree-i profile in direction w. -/
theorem self_aw_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (w : 𝔼) (i : ℕ) :
    let B := fun y : 𝔽 => ∑ k : Fin 6, (y k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), w⟫ : ℝ)
    let D := fun z η => (⟪conformalField u a (X z η), w⟫ : ℝ)
    ContinuousOn (fun t => harmonicProj 5 i (y t)) (Icc (-1) 1) ∧
    ContinuousOn (fun t => harmonicProj 5 i (D t)) (Icc (-1) 1) ∧
    ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun z => harmonicProj 5 i (y z))
      ((1 - t ^ 2)⁻¹ • harmonicProj 5 i (D t)) t := by
  intro B₀
  obtain ⟨B, hb, h, -⟩ := self_angular_frame e
  rw [← show ⇑B = B₀ from funext hb]
  intro a r X y D
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cu, cv, -⟩ := self_adjacent_continuous hu B a h ha
  refine self_pair_projection i (f := y) (D := D) ?_ ?_ (fun t ht η => ?_)
  · exact cu.inner (𝕜 := ℝ) (continuousOn_const (c := w))
  · exact cv.inner (𝕜 := ℝ) (continuousOn_const (c := w))
  · exact (self_jc_meridian hu B a h ha w η).2.2 t ht

end HarmonicMap
