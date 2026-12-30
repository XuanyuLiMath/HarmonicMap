module

public import HarmonicMap.SixSphere.SelfMomentNineMass
public import HarmonicMap.SixSphere.SelfMomentNineMul
public import HarmonicMap.SixSphere.SelfMomentNineSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear bound for an adjacent pair

III.3E.5, `main.tex` lines 13373–13394. Only the scalar term
requires harmonicity of the two inputs.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- A general gap and two independent directions in the opposite-parity pairing. -/
theorem self_moment_nine_bound (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {g : ℝ} (hg : 64 ≤ g ^ 2) (a : ℝ) (t d : Fin 6 → ℝ)
    {i j : ℕ} (hij : i + 1 = j ∨ j + 1 = i) {U V : Fin 7 → 𝓛}
    (hU : ∀ r, U r ∈ sphericalHarmonic 6 i) (hV : ∀ r, V r ∈ sphericalHarmonic 6 j) :
    |selfMomentPair e g a t d U V| ≤
      (|g| * Real.sqrt (∑ i, t i ^ 2) + |a| * Real.sqrt (∑ i, d i ^ 2) / 2) *
        Real.sqrt (selfOddMass U) * Real.sqrt (selfOddMass V) := by
  have ht : 0 ≤ ∑ i, t i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hm := Real.sqrt_le_sqrt (self_moment_nine_mass e hg t U)
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) ht), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs] at hm
  let A := selfMomentAction e g t U
  have hl := (self_moment_nine_inner A V).trans (mul_le_mul_of_nonneg_right hm
    (Real.sqrt_nonneg _))
  have hr := self_moment_nine_sum U V
    (A := fun r => ⟪sphereMul 6 (selfMomentLift e d) (U r), V r⟫)
    (R := ‖selfMomentLift e d‖ / 2) (by positivity)
    (fun r => self_moment_nine_mul _ hij (hU r) (hV r))
  rw [self_moment_nine_action]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add hl (mul_le_mul_of_nonneg_left hr (abs_nonneg a))).trans ?_
  rw [← self_moment_lift_norm e d, Real.sqrt_sq (norm_nonneg _)]
  exact le_of_eq (by ring)

end HarmonicMap
