module

public import HarmonicMap.Calculus.LinearHomExt
import HarmonicMap.Link.Array

/-!
# The angular derivative in the mixed interaction

III.4C.2, (4C.4) of `main.tex`. In the integrands of (W7) and (AE),
the transverse derivative paired with the weak target vector is the
derivative of the weak component along the strong displacement.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- The weak component and strong displacement have smooth homogeneous extensions. -/
theorem self_aw_four_smooth {U : 𝔽 → 𝔼} (hu : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ)
    (b : 𝔼) (P : 𝔼 →L[ℝ] 𝔽) :
    let y := fun w => (⟪U w, b⟫ : ℝ)
    let B := fun w => P (U w) - w
    ContDiffOn ℝ ∞ (homExt y) {0}ᶜ ∧ ContDiffOn ℝ ∞ (homExt B) {0}ᶜ := by
  intro y B
  exact ⟨hu.inner ℝ contDiffOn_const, (contDiffOn_homExt_CLM_comp P hu).sub
    (contDiffOn_homExt_clm (d := 5) (ContinuousLinearMap.id ℝ 𝔽))⟩

/-- The radial part of either direction vanishes under the degree-zero derivative. -/
theorem self_aw_four_tangent {U : 𝔽 → 𝔼} (hu : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ)
    (b : 𝔼) (p : 𝔽 → 𝔽) (η : 𝕋) :
    let y := fun w => (⟪U w, b⟫ : ℝ)
    let g := fun w => (⟪w, p w⟫ : ℝ)
    (⟪fderiv ℝ (homExt U) η (p η - g η • (η : 𝔽)), b⟫ : ℝ) =
      fderiv ℝ (homExt y) η (p η - (η : 𝔽)) := by
  intro y g
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.inner ℝ contDiffOn_const
  have hn := ne_of_mem_sphere η.2 one_ne_zero
  rw [map_sub, map_smul, fderiv_homExt_apply_self_eq_zero hu hn, smul_zero, sub_zero,
    map_sub, fderiv_homExt_apply_self_eq_zero hy hn, sub_zero]
  have hb : conformalField (fun _ : 𝔽 => b) (p η) (η : 𝔽) = 0 := by
    simp [conformalField, show homExt (fun _ : 𝔽 => b) = fun _ => b from rfl]
  unfold y
  rw [fderiv_homExt_inner hu (f := fun _ => b) contDiffOn_const η.2, hb,
    inner_zero_right, add_zero]
  rfl

end HarmonicMap
