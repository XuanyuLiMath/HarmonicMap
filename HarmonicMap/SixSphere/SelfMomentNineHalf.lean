module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Analysis.LadderNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The coordinate estimate for adjacent degrees

III.3E.5, `main.tex` lines 13381–13393. The recurrence of I.4
preserves the squared raising bound 1/4, since the lowering
operator is adjoint to the previous raising operator.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_nine_raise {a : 𝔼} (ha : ‖a‖ = 1) {i : ℕ} {U : 𝓛}
    (hU : U ∈ sphericalHarmonic 6 i) :
    ‖dirStep 6 (i + 1) a U‖ ^ 2 ≤ 1 / 4 * ‖U‖ ^ 2 := by
  induction i generalizing U with
  | zero =>
    rw [← (sphereMul_zero_dirStep a a hU hU).1]
    have h := ((sphere_harmonicLadder ha).zero U hU).2
    push_cast at h
    linarith only [h, sq_nonneg ‖U‖]
  | succ k ih =>
    have hq := dirStep_mem k a U
    have hd : ‖dirStep 6 k a U‖ ^ 2 ≤ 1 / 4 * ‖U‖ ^ 2 := by
      refine HarmonicLadder.sq_le_of_adjoint (by norm_num) ?_ (ih hq)
      rw [← real_inner_self_eq_norm_sq, inner_dirStep_left _ _ _ hq, ← sphereMul_symm,
        real_inner_comm, ← inner_dirStep_left _ _ _ hU, real_inner_comm]
      exact real_inner_le_norm _ _
    have h := (sphere_harmonicLadder ha).identity6 (l := k) hU (dirStep_mem (k + 2) a U)
      hq (sphereMul_eq_dirStep_add (l := k) a hU).1
    change ‖dirStep 6 (k + 2) a U‖ ^ 2 ≤ _
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (k : ℝ) + 9)
    linarith only [h, mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * (k : ℝ) + 5)]

/-- The factor 1/2 in the scalar part of (M.9), for either order of adjacent degrees. -/
theorem self_moment_nine_half {a : 𝔼} (ha : ‖a‖ = 1) {i j : ℕ}
    (hij : i + 1 = j ∨ j + 1 = i) {U V : 𝓛}
    (hU : U ∈ sphericalHarmonic 6 i) (hV : V ∈ sphericalHarmonic 6 j) :
    |⟪sphereMul 6 a U, V⟫| ≤ 1 / 2 * ‖U‖ * ‖V‖ := by
  have up {k : ℕ} {P Q : 𝓛} (hp : P ∈ sphericalHarmonic 6 k)
      (hq : Q ∈ sphericalHarmonic 6 (k + 1)) :
      |⟪sphereMul 6 a P, Q⟫| ≤ 1 / 2 * ‖P‖ * ‖Q‖ := by
    rw [sphereMul_symm, ← inner_dirStep_left _ _ _ hq]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
    exact moment_nine_raise ha hp
  rcases hij with rfl | rfl
  · exact up hU hV
  · rw [sphereMul_symm, real_inner_comm, mul_right_comm]
    exact up hV hU

end HarmonicMap
