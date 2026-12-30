module

public import HarmonicMap.Defs.CurrentOperator
import HarmonicMap.Calculus.LinearHomExt
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.HomExtHessian
import Mathlib.Tactic.Ring

/-!
# The angular current and a linear multiplier

III.2C.3, `main.tex` lines 11339–11362. The radial terms in the derivative
of a coordinate cancel inside each rotation generator.
-/

open Metric Finset
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

private theorem mode_coordinate_product {g : 𝔽 → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (a : 𝔽) (η : 𝕋) (i j : Fin 6) :
    angularDeriv i j (fun w => (⟪w, a⟫ : ℝ) • g w) η =
      ⟪(η : 𝔽), a⟫ * angularDeriv i j g η +
        a j * g η * η.val i - g η * η.val j * a i := by
  let z := fun w => (⟪w, a⟫ : ℝ)
  have hz : z = fun w => innerSL ℝ a w := funext fun w => real_inner_comm a w
  have hc : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ := by
    rw [hz]
    exact contDiffOn_homExt_clm (innerSL ℝ a)
  have hd (k : Fin 6) : fderiv ℝ (homExt z) η (EuclideanSpace.single k 1) =
      a k - η.val k * z η := by
    change conformalField z (EuclideanSpace.single k 1) η = _
    rw [hz, conformalField_clm _ _ η.2]
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, smul_eq_mul]
  have hp (k : Fin 6) : fderiv ℝ (homExt fun w => z w • g w) η (EuclideanSpace.single k 1) =
      (a k - η.val k * z η) * g η + z η * fderiv ℝ (homExt g) η (EuclideanSpace.single k 1) := by
    rw [fderiv_homExt_smul_field hc hg (ne_of_mem_sphere η.2 one_ne_zero), hd,
      homExt_apply_sphere _ η.2, homExt_apply_sphere _ η.2, smul_eq_mul, smul_eq_mul]
  change angularDeriv i j (fun w => z w • g w) η =
    z η * angularDeriv i j g η + a j * g η * η.val i - g η * η.val j * a i
  rw [angularDeriv, angularDeriv, hp, hp]
  ring

/-- Commuting the current operator past a coordinate produces two contractions. -/
theorem self_mode_commutator {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (a : 𝔽) (η : 𝕋) :
    currentOperator (fun w => (⟪w, a⟫ : ℝ) • B w) η =
      (⟪(η : 𝔽), a⟫ : ℝ) • currentOperator B η + (⟪B η, a⟫ : ℝ) • (η : 𝔽) -
        (⟪(η : 𝔽), B η⟫ : ℝ) • a := by
  ext i
  change (∑ j, angularDeriv i j (fun w => (⟪w, a⟫ : ℝ) • B w j) η) =
    ⟪(η : 𝔽), a⟫ * (∑ j, angularDeriv i j (fun w => B w j) η) +
      ⟪B η, a⟫ * η.val i - ⟪(η : 𝔽), B η⟫ * a i
  rw [mul_sum, PiLp.inner_apply (B η) a, PiLp.inner_apply (η : 𝔽) (B η),
    sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  exact mode_coordinate_product (g := fun w => B w j)
    (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ) hB) a η i j

end HarmonicMap
