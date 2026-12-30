module

public import HarmonicMap.SixSphere.SelfAdjacentContinuous
public import HarmonicMap.SixSphere.SelfStrongBasis
import HarmonicMap.SixSphere.SelfAngularFrame

/-!
# Joint continuity of the two angular components

III.4C.2 of `main.tex`. The full strong and weak coordinates
are continuous on the closed cylinder of the matched link.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The weak component y and the strong coordinate vector p, including the poles. -/
theorem self_aw_coordinates {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let p := fun z η => P (u (X z η))
    ContinuousOn y.uncurry 𝕂 ∧ ContinuousOn p.uncurry 𝕂 := by
  intro B a P X y p
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  obtain ⟨C, -, -, hC⟩ := self_strong_basis f
  have cu := (self_adjacent_continuous hu B' a h (e.norm_eq_one _)).1
  rw [show ⇑B' = B from funext hB] at cu
  have cp : Continuous P := by
    rw [← show ⇑C.toContinuousLinearMap.adjoint = P from hC]
    exact C.toContinuousLinearMap.adjoint.continuous
  exact ⟨cu.inner (𝕜 := ℝ) (continuousOn_const (c := f (Fin.last 6))), cp.comp_continuousOn cu⟩

end HarmonicMap
