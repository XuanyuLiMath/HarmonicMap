module

public import HarmonicMap.SixSphere.SelfWHModes
public import HarmonicMap.SixSphere.SelfDeltaPair
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Positivity

/-!
# Summability of the orthogonal contraction coordinates

III.4E.2 of `main.tex`. Both series in (AW3) are controlled by
the same strong angular mass after shifting the indices.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The two strong coordinates in a row of (4C.4) have summable squared norms. -/
theorem self_wh_masses (g : Fin 6 → 𝕋 → ℝ) (hg : ∀ k, Continuous (g k)) :
    let B := fun n k => harmonicProj 5 n (g k)
    let Q := fun n j => ∑ k, degreeStep 5 (n + 1) k (B j k)
    let A := fun n => (selfModeU n)⁻¹ • Q n n
    let L := fun n => (selfModeV (n + 2))⁻¹ • Q n (n + 2)
    let M := fun n => ∑ k, ‖B n k‖ ^ 2
    Summable M ∧ Summable (fun n => ‖A n‖ ^ 2) ∧ Summable (fun n => ‖L n‖ ^ 2) ∧
      ∀ n, ‖A (n + 2)‖ ^ 2 + ‖L n‖ ^ 2 ≤ M (n + 2) := by
  intro B Q A L M
  have hm : Summable M := by
    apply (summable_nat_add_iff 1).mp
    unfold M
    refine summable_sum fun k _ => ?_
    have h := memLp_of_continuous_sphere (hg k)
    have he := (self_delta_pair h h).summable
    simpa only [B, real_inner_self_eq_norm_sq] using he
  have hp (n) : ‖A (n + 2)‖ ^ 2 + ‖L n‖ ^ 2 ≤ M (n + 2) :=
    self_wh_modes (n + 1) (b := B (n + 2)) (fun _ => harmonicProj_mem _ _ _)
  have hs := (summable_nat_add_iff 2).mpr hm
  refine ⟨hm, (summable_nat_add_iff 2).mp ?_, ?_, hp⟩
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans (hp n)) hs
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans (hp n)) hs

end HarmonicMap
