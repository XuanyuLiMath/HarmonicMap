module

public import HarmonicMap.SixSphere.SelfAngularCurrent
import HarmonicMap.Calculus.LinearHomExt

/-!
# The angular position vector under rotations

III.2A.2, `main.tex` lines 10527–10547. The angular position is an
eigenfield of the current operator with eigenvalue five.
-/

open Metric Finset
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

private theorem angular_coordinate {η : 𝔽} (hw : η ∈ sphere (0 : 𝔽) 1) (i j : Fin 6) :
    fderiv ℝ (homExt fun y : 𝔽 => y j) η (EuclideanSpace.single i 1) =
      (if i = j then 1 else 0) - η i * η j := by
  have h := conformalField_clm (d := 5) (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ)
    (EuclideanSpace.single i 1) hw
  simp only [conformalField, EuclideanSpace.coe_proj, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, smul_eq_mul] at h
  simpa only [EuclideanSpace.single, PiLp.single_apply, eq_comm] using h

/-- The current operator acts by five on the angular identity map. -/
theorem self_angular_identity {η : 𝔽} (hw : η ∈ sphere (0 : 𝔽) 1) :
    currentOperator (fun y : 𝔽 => y) η = (5 : ℝ) • η := by
  ext i
  change ∑ j, angularDeriv i j (fun y : 𝔽 => y j) η = 5 * η i
  have he (j : Fin 6) : angularDeriv i j (fun y : 𝔽 => y j) η =
      η i - (if i = j then η i else 0) := by
    rw [angularDeriv, angular_coordinate hw, angular_coordinate hw, ite_eq_left rfl]
    split
    · subst j; ring
    · ring
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
  norm_num
  ring

/-- Subtracting the position vector commutes with taking the angular current. -/
theorem self_angular_current_sub {U : 𝔽 → 𝔽} (hu : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ)
    {η : 𝔽} (hw : η ∈ sphere (0 : 𝔽) 1) :
    currentOperator (fun y => U y - y) η = currentOperator U η - (5 : ℝ) • η := by
  have hz : η ∈ ({0} : Set 𝔽)ᶜ := by
    have hn := mem_sphere_zero_iff_norm.mp hw
    intro he
    rw [Set.mem_singleton_iff] at he
    simp [he] at hn
  have hd {f : 𝔽 → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) :
      DifferentiableAt ℝ (homExt f) η :=
    (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_compl_singleton.mem_nhds hz)
  rw [← self_angular_identity hw]
  ext i
  change ∑ j, angularDeriv i j (fun y => U y j - y j) η =
    (∑ j, angularDeriv i j (fun y => U y j) η) - ∑ j, angularDeriv i j (fun y : 𝔽 => y j) η
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h₁ : DifferentiableAt ℝ (homExt fun y => U y j) η :=
    hd (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ) hu)
  have h₂ : DifferentiableAt ℝ (homExt fun y : 𝔽 => y j) η :=
    hd (contDiffOn_homExt_clm (d := 5) (EuclideanSpace.proj j))
  have he : (homExt fun y => U y j - y j) =
      (homExt fun y => U y j) - (homExt fun y : 𝔽 => y j) := rfl
  simp only [angularDeriv, he, fderiv_sub h₁ h₂, sub_apply]
  ring

end HarmonicMap
