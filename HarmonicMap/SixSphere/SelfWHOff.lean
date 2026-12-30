module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Analysis.LadderNorms
import HarmonicMap.SixSphere.MeanEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The angular-one contribution to the weak height estimate

III.4A.4, `main.tex` lines 13866–13879. The absence of a constant after
two lowering steps improves the degree-one bound. Keep the exact
raising identity at degree two when charging the cubic cross term.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem wh_off_adjoint (a : 𝔼) (j : ℕ) {φ : 𝓛}
    (hp : φ ∈ sphericalHarmonic 6 (j + 1)) {c : ℝ} (hc : 0 ≤ c)
    (hu : ‖dirStep 6 (j + 1) a (dirStep 6 j a φ)‖ ^ 2 ≤ c * ‖dirStep 6 j a φ‖ ^ 2) :
    ‖dirStep 6 j a φ‖ ^ 2 ≤ c * ‖φ‖ ^ 2 := by
  refine HarmonicLadder.sq_le_of_adjoint hc ?_ hu
  rw [← real_inner_self_eq_norm_sq, inner_dirStep_left _ _ _ (dirStep_mem j a φ),
    ← sphereMul_symm, real_inner_comm, ← inner_dirStep_left _ _ _ hp, real_inner_comm]
  exact real_inner_le_norm _ _

/-- The degree-one gain minus the cubic loss off the zonal quadratic. -/
theorem self_wh_off {a : 𝔼} (ha : ‖a‖ = 1) {φ ψ : 𝓛}
    (hp : φ ∈ sphericalHarmonic 6 2) (hq : ψ ∈ sphericalHarmonic 6 4)
    (hz : dirStep 6 0 a (dirStep 6 1 a φ) = 0) :
    20 * ‖dirStep 6 1 a φ‖ ^ 2 - 25 * ‖dirStep 6 3 a φ + dirStep 6 3 a ψ‖ ^ 2 ≤
      1.5 * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) := by
  have h₁ : ‖dirStep 6 1 a φ‖ ^ 2 ≤ 1 / 9 * ‖φ‖ ^ 2 := by
    refine wh_off_adjoint a 1 hp (by norm_num) ?_
    have h := dirStep_mem 1 a φ
    have he := (sphere_harmonicLadder ha).identity6 (l := 0) h (dirStep_mem 2 a _)
      (dirStep_mem 0 a _) (sphereMul_eq_dirStep_add (l := 0) a h).1
    norm_num [hz] at he
    linarith only [he]
  have h₄ : ‖dirStep 6 3 a ψ‖ ^ 2 ≤ 32 / 143 * ‖ψ‖ ^ 2 := by
    refine wh_off_adjoint a 3 hq (by norm_num) ?_
    have h := dirStep_mem 3 a ψ
    exact (sphere_harmonicLadder ha).up_six_2 h (dirStep_mem 4 a _)
      (dirStep_mem 2 a _) (sphereMul_eq_dirStep_add (l := 2) a h).1
  have hu := (sphere_harmonicLadder ha).identity6 (l := 1) hp (dirStep_mem 3 a _)
    (dirStep_mem 1 a _) (sphereMul_eq_dirStep_add (l := 1) a hp).1
  norm_num at hu
  have hw := weighted_pair_nonneg (dirStep 6 3 a φ) (dirStep 6 3 a ψ)
    (a := 0.8) (w := 0.8) (c := 1) (by norm_num) (by norm_num) (by norm_num) 1
  rw [norm_add_sq_real]
  linarith only [h₁, h₄, hu, hw, sq_nonneg ‖φ‖, sq_nonneg ‖ψ‖]

end HarmonicMap
