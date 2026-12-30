module

public import HarmonicMap.SixSphere.SelfCylSummable
import HarmonicMap.Sphere.Parseval
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convergence for the strong even reflection

III.3B.3 and III.5B.2 of `main.tex`. The Dirichlet series dominates each
reflection component, in particular the high sum of (RE12).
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

/-- The high series of (RE12) converges on each strong target coordinate. -/
theorem self_hr_summable {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (T : 𝓛 →ₗᵢ[ℝ] 𝓛) :
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let n := fun j => ‖(2 : ℝ)⁻¹ • (P j + T (P j))‖ ^ 2
    Summable (fun i => sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7)) := by
  intro P n
  have h (j) : n j ≤ ‖P j‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith only [norm_add_le (P j) (T (P j)), T.norm_map (P j)]
  have hs : Summable (fun j => sphericalEigenvalue 6 j * ‖P j‖ ^ 2) := by
    simpa only [harmonicComponentSq_eq_normSq] using (sphere_dirichlet_parseval 6 y hy).summable
  have hi : Function.Injective (fun i : ℕ => 2 * i + 7) := fun _ _ h => by simpa using h
  exact Summable.of_nonneg_of_le (fun _ => mul_nonneg (eig6_nonneg _) (sq_nonneg _))
    (fun _ => mul_le_mul_of_nonneg_left (h _) (eig6_nonneg _)) (hs.comp_injective hi)

end HarmonicMap
