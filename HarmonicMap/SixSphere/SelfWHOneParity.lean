module

public import HarmonicMap.SixSphere.SelfCylField
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The degree-one angular profile of an even field

III.4F.1, (WH4) of `main.tex`, lines 15546–15590. Reversing
the height is equivalent to applying the angular antipodal map
to an even field. Its linear angular projection is odd in height
and so has zero boundary value at the equator.
-/

open Metric Set
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- The first angular projection reverses sign under reflection in the equator. -/
theorem self_wh_one_parity {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (he : ∀ ξ, y (-ξ) = y ξ) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    ∀ z ∈ Icc (-1 : ℝ) 1, V 1 (-z) = -V 1 z := by
  intro I
  obtain ⟨B, hB, h, -⟩ := self_angular_frame e
  rw [← show ⇑B = I from funext hB]
  intro a F V z hz
  let r := Real.sqrt (1 - z ^ 2)
  let g := fun w : 𝔽 => y (B (r • w) + z • a)
  have hr : r ^ 2 + z ^ 2 = 1 := by
    unfold r
    rw [Real.sq_sqrt (by nlinarith [hz.1, hz.2]), sub_add_cancel]
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ :=
    (self_cyl_smooth hy B a h (e.norm_eq_one _) r z hr).1
  have hf : (fun η : 𝕋 => y (F (-z) η)) = fun η : 𝕋 => g (-(η : 𝔽)) := by
    funext η
    unfold F g r
    rw [neg_sq, neg_smul, smul_neg, map_neg, ← he (-(B _) + z • a), neg_add, neg_neg]
  unfold V
  rw [hf, harmonicProj_neg hg 1, pow_one, neg_one_smul]

/-- The even field has no first angular harmonic at height zero. -/
theorem self_wh_one_equator {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (he : ∀ ξ, y (-ξ) = y ξ) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    V 1 0 = 0 := by
  intro I a F V
  have h : V 1 (-0) = -V 1 0 := self_wh_one_parity hy e he 0 (by norm_num)
  rw [neg_zero] at h
  have hz : (2 : ℝ) • V 1 0 = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_neg_eq.mpr h.symm
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end HarmonicMap
