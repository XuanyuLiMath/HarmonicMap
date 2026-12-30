module

public import HarmonicMap.SixSphere.SelfAWThreeSeries
import HarmonicMap.SixSphere.SelfWHNeighbor
import HarmonicMap.SixSphere.SelfWHRaising
import HarmonicMap.SixSphere.SelfDeltaPair
import HarmonicMap.Sphere.ParityParts

/-!
# The adjacent angular series above degree two

III.4E.2, `main.tex` lines 15313–15333. Remove the first three raising
pairings of (4C.3) and apply the degree budgets leading to (WH2).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The angular integral after removing the interactions starting below degree three. -/
theorem self_wh_neighbor_series {y : 𝕋 → ℝ} (hy : Continuous y) (J : 𝔽)
    {τ : ℝ} (hs : 0 ≤ τ) (hj : ‖J‖ ^ 2 ≤ 84.2 ^ 2 * τ) :
    let V := fun n => harmonicProj 5 n y
    let T := fun n => ⟪sphereMul 5 J (V n), V (n + 1)⟫
    let M := fun n => ‖V n‖
    |1 / 2 * (∫ η, ⟪(η : 𝔽), J⟫ * y η ^ 2 ∂σ) - T 0 - T 1 - T 2| ≤
      (4.5 + 6.5 * τ) * M 3 ^ 2 + (27.5 + 34 * τ) * M 4 ^ 2 +
        (45 + 34 * τ) * (∑' i, M (i + 5) ^ 2) := by
  intro V T M
  have ht : HasSum T (1 / 2 * ∫ η, ⟪(η : 𝔽), J⟫ * y η ^ 2 ∂σ) :=
    self_aw_three_series hy J
  have tail := (hasSum_nat_add_iff' 3).mpr ht
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    ← sub_sub, ← sub_sub] at tail
  rw [← tail.tsum_eq]
  have hm : Summable (fun n => M n ^ 2) := by
    apply (summable_nat_add_iff 1).mp
    have h := memLp_of_continuous_sphere hy
    simpa only [M, V, real_inner_self_eq_norm_sq] using (self_delta_pair h h).summable
  have he (n : ℕ) : |T n| ≤ selfChainWeight n 0 * ‖J‖ * M n * M (n + 1) :=
    self_wh_raising n J (harmonicProj_mem 5 n y) (harmonicProj_mem 5 (n + 1) y)
  refine self_wh_neighbor hs hj hm ht.summable ?_ ?_
  · rw [← self_wh_weights.2.1]
    exact he 3
  · intro n _
    exact (he n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (self_wh_weights.2.2 n) (norm_nonneg J))
      (norm_nonneg (V n))) (norm_nonneg (V (n + 1))))

end HarmonicMap
