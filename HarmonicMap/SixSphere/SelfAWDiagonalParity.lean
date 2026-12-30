module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# Antipodal parity in one angular degree

III.4C.2, (4C.2) of `main.tex` lines 14689–14703. The antipodal map
multiplies the second projection by a sign, which disappears from
its squared norm.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

private theorem diagonal_parity_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p q : V) :
    ⟪(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q, (1 / 2 : ℝ) • p + (-(1 / 2) : ℝ) • q⟫ =
      (‖p‖ ^ 2 - ‖q‖ ^ 2) / 4 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm p q]
  ring

/-- In each degree the parity pairing is a quarter of the difference of the masses. -/
theorem self_aw_diagonal_parity {f g : 𝔽 → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (n : ℕ) :
    let E := fun η : 𝕋 => (f η + g (-(η : 𝔽))) / 2
    let O := fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2
    ⟪harmonicProj 5 n E, harmonicProj 5 n O⟫ =
      (‖harmonicProj 5 n (fun η : 𝕋 => f η)‖ ^ 2 -
        ‖harmonicProj 5 n (fun η : 𝕋 => g η)‖ ^ 2) / 4 := by
  intro E O
  have mf := memLp_sphere_of_continuousOn_homExt 5 f hf.continuousOn
  have mg := memLp_sphere_of_continuousOn_homExt 5 (fun ξ => g (-ξ))
    (contDiffOn_homExt_comp_neg hg).continuousOn
  have lin := fun t : ℝ => harmonicProj_linear_combo (j := n) (1 / 2) t
    mf.coeFn_toLp.symm mg.coeFn_toLp.symm
  have he : E = fun η : 𝕋 => 1 / 2 * f η + 1 / 2 * g (-(η : 𝔽)) := by
    funext η
    unfold E
    ring
  have ho : O = fun η : 𝕋 => 1 / 2 * f η + -(1 / 2) * g (-(η : 𝔽)) := by
    funext η
    unfold O
    ring
  rw [he, ho, lin (1 / 2), lin (-(1 / 2)), diagonal_parity_inner, harmonicProj_neg hg n,
    norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

end HarmonicMap
