module

public import HarmonicMap.SixSphere.SelfWHReflect
public import HarmonicMap.SixSphere.SelfCylEnergy
public import HarmonicMap.SixSphere.SelfCylSlices
import HarmonicMap.SixSphere.SelfAngularFrame
import Mathlib.Tactic.Linarith

/-!
# Opposite heights in angular degree one

III.4F.1 of `main.tex`. Use the same projection identity for the field and
for the axial differential. Differentiation interchanges the two parities.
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

/-- The two squared norms of the antipodal parts add up to the symmetric average. -/
theorem self_wh_one_reflect {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (z : ℝ) (hz : 0 < 1 - z ^ 2) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (t : ℝ) (w : 𝔽) => I (Real.sqrt (1 - t ^ 2) • w) + t • a
    let E := fun ξ => (y ξ + y (-ξ)) / 2
    let O := fun ξ => (y ξ - y (-ξ)) / 2
    let V := fun (g : 𝔼 → ℝ) t => harmonicProj 5 1 (fun η : 𝕋 => g (F t η))
    (∀ η : 𝕋, F z η ∈ sphere (0 : 𝔼) 1) ∧
      (‖V y z‖ ^ 2 + ‖V y (-z)‖ ^ 2) / 2 = ‖V E z‖ ^ 2 + ‖V O z‖ ^ 2 := by
  intro I a F E O V
  obtain ⟨B, hB, h, -⟩ := self_angular_frame e
  have hb : ⇑B = I := funext hB
  have hg (t) (ht : 0 < 1 - t ^ 2) :
      ContDiffOn ℝ ∞ (homExt (fun w => y (F t w))) {0}ᶜ ∧
        ∀ η : 𝕋, F t η ∈ sphere (0 : 𝔼) 1 := by
    have hr : Real.sqrt (1 - t ^ 2) ^ 2 + t ^ 2 = 1 := by
      rw [Real.sq_sqrt ht.le, sub_add_cancel]
    have hs := self_cyl_smooth hy B a h (e.norm_eq_one _) _ _ hr
    unfold F
    rw [← hb]
    exact ⟨hs.1, fun η => (hs.2 η η.2).1⟩
  obtain ⟨hc, hf⟩ := hg z hz
  have hc' := (hg (-z) (by rwa [neg_sq])).1
  have he := congrFun (congrFun (self_cyl_slices y e).1 1) z
  have ho := congrFun (congrFun (self_cyl_slices y e).2 1) z
  change V E z = _ at he
  change V O z = _ at ho
  refine ⟨hf, ?_⟩
  rw [he, ho]
  exact (self_wh_reflect hc hc' 1).2.2

end HarmonicMap
