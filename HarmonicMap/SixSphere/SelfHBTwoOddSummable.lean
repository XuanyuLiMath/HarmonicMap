module

public import HarmonicMap.SixSphere.SelfCylSummable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# High odd projection series

III.5D.2 and III.6A.1 of `main.tex`. The norm of the odd part of a round
projection never exceeds the full norm.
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

/-- Summability of the high odd series on an individual strong coordinate. -/
theorem self_hb_two_odd_summable {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (T : 𝓛 →ₗᵢ[ℝ] 𝓛) :
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let n := fun j => ‖(2 : ℝ)⁻¹ • (P j - T (P j))‖ ^ 2
    Summable (fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * n (2 * i + 7)) := by
  intro P n
  have h (j) : n j ≤ ‖P j‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith only [norm_sub_le (P j) (T (P j)), T.norm_map (P j)]
  have hs := (self_cyl_summable hy (z := fun j => ‖P j‖ ^ 2 - n j)
    (fun j => sub_nonneg.mpr (h j)) (fun j => sub_le_self _ (sq_nonneg _))).2
  simpa only [P, sub_sub_cancel] using hs

end HarmonicMap
