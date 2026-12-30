module

public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Sphere.Parseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Summability of the high round degrees

III.4E.2–3 of `main.tex`, (RE11). The round Dirichlet series controls
the even tail and the odd tail after removal of the zonal mass.
-/

open MeasureTheory Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- Both high degree series converge for every admissible choice of removed mass. -/
theorem self_cyl_summable {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    {z : ℕ → ℝ} :
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    (∀ j, 0 ≤ z j) → (∀ j, z j ≤ ‖P j‖ ^ 2) →
    Summable (fun j => sphericalEigenvalue 6 (2 * j + 4) * ‖P (2 * j + 4)‖ ^ 2) ∧
      Summable (fun j => (2.33 * sphericalEigenvalue 6 (2 * j + 7) - 47.78) *
        (‖P (2 * j + 7)‖ ^ 2 - z (2 * j + 7))) := by
  intro P hz hb
  have hs : Summable (fun j => sphericalEigenvalue 6 j * ‖P j‖ ^ 2) := by
    simpa only [harmonicComponentSq_eq_normSq] using (sphere_dirichlet_parseval 6 y hy).summable
  have hi (k : ℕ) : Function.Injective (fun j : ℕ => 2 * j + k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel h)
  have hc (j : ℕ) : 0 ≤ 2.33 * sphericalEigenvalue 6 (2 * j + 7) - 47.78 := by
    norm_num [sphericalEigenvalue]
    nlinarith only [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]
  refine ⟨hs.comp_injective (hi 4), Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hc j) (sub_nonneg.mpr (hb _))) (fun j => ?_)
    ((hs.comp_injective (hi 7)).mul_left 2.33)⟩
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (hz _)) (hc j)).trans ?_
  simp only [Function.comp_apply, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) (sq_nonneg _)

end HarmonicMap
