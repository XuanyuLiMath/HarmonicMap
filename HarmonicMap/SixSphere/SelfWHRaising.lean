module

public import HarmonicMap.SixSphere.SelfChainNorm
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raising bounds for adjacent weak harmonics

III.4E.2, (WH2) in `main.tex` lines 15310–15335. The chain estimate
of III.2C.3 gives the two low angular factors and the uniform bound
for the remaining pairs.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Pairing with the next angular degree sees only the raising step in direction J. -/
theorem self_wh_raising (n : ℕ) (J : 𝔽) {u v : 𝓛}
    (hu : u ∈ sphericalHarmonic 5 n) (hv : v ∈ sphericalHarmonic 5 (n + 1)) :
    |⟪sphereMul 5 J u, v⟫| ≤ selfChainWeight n 0 * ‖J‖ * ‖u‖ * ‖v‖ := by
  obtain ⟨a, ha, hj⟩ : ∃ a : 𝔽, ‖a‖ = 1 ∧ ‖J‖ • a = J := by
    by_cases hJ : J = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hJ]⟩
    · exact ⟨‖J‖⁻¹ • J, norm_smul_inv_norm hJ, smul_inv_smul₀ (norm_ne_zero_iff.mpr hJ) J⟩
  conv_lhs =>
    rw [← hj, sphereMul_smul, real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg J)]
  rw [sphereMul_symm, ← inner_dirStep_left _ _ _ hv]
  have h := (abs_real_inner_le_norm (dirStep 5 (n + 1) a u) v).trans
    (mul_le_mul_of_nonneg_right (self_chain_norm ha n hu) (norm_nonneg v))
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg J)).trans_eq ?_
  ring

/-- The first two factors used in (WH2) and the half bound on every raising step. -/
theorem self_wh_weights :
    selfChainWeight 2 0 = Real.sqrt (9 / 40) ∧
    selfChainWeight 3 0 = Real.sqrt (7 / 30) ∧
    ∀ n, selfChainWeight n 0 ≤ 1 / 2 := by
  unfold selfChainWeight
  refine ⟨congrArg Real.sqrt (by norm_num), congrArg Real.sqrt (by norm_num), ?_⟩
  intro n
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  rw [Nat.cast_zero, div_le_iff₀ (by positivity)]
  linarith only

end HarmonicMap
