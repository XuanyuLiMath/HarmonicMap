module

public import HarmonicMap.SixSphere.SelfCylParity
import HarmonicMap.SixSphere.SelfAngularFrame

/-!
# Antipodal parts on the latitudes

III.2A.1 and III.4E.3 of `main.tex`. Changing the sign of a point
changes both its height and its horizontal direction.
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

/-- The two antipodal parts in the notation of the weak interaction. -/
theorem self_cyl_slices (y : 𝔼 → ℝ) (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (w : 𝔽) => I (Real.sqrt (1 - z ^ 2) • w) + z • a
    let E := fun ξ => (y ξ + y (-ξ)) / 2
    let O := fun ξ => (y ξ - y (-ξ)) / 2
    let g := fun z w => y (F z w)
    (fun i z => harmonicProj 5 i (fun η : 𝕋 => E (F z η))) =
      (fun i z => harmonicProj 5 i (fun η : 𝕋 => (g z η + g (-z) (-(η : 𝔽))) / 2)) ∧
    (fun i z => harmonicProj 5 i (fun η : 𝕋 => O (F z η))) =
      (fun i z => harmonicProj 5 i (fun η : 𝕋 => (g z η - g (-z) (-(η : 𝔽))) / 2)) := by
  intro I a F E O g
  obtain ⟨B, hB, -⟩ := self_angular_frame e
  have h (z : ℝ) (w : 𝔽) : F (-z) (-w) = -F z w := by
    unfold F
    rw [← show ⇑B = I from funext hB, neg_sq, smul_neg, map_neg, neg_smul, neg_add]
  unfold E O g
  simp only [h, and_self]

end HarmonicMap
