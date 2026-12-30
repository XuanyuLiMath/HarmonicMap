module

public import HarmonicMap.Sphere.DirStep
public import HarmonicMap.SixSphere.SelfZonalBasic
import HarmonicMap.Analysis.LadderNorms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp bounds for raising and lowering by height

III.4A.1 and III.4A.4, `main.tex` lines 13682–13698 and 13863–13877.
The zonal coefficients satisfy the same recurrence as the ladder
energy identity. Adjointness supplies the lowering bound at each step.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem wh_raise_coeff (j : ℕ) :
    (2 * (j : ℝ) + 9) * selfZonalC (j + 1) ^ 2 =
      1 + (2 * (j : ℝ) + 5) * selfZonalC j ^ 2 := by
  rw [self_zonal_c_sq, self_zonal_c_sq, Nat.cast_succ,
    show 2 * ((j : ℝ) + 1) + 5 = 2 * j + 7 by ring,
    show 2 * ((j : ℝ) + 1) + 7 = 2 * j + 9 by ring]
  field_simp
  ring

private theorem wh_lower_of_raise {a : 𝔼} {j : ℕ} {φ : 𝓛}
    (hp : φ ∈ sphericalHarmonic 6 (j + 1))
    (hu : ∀ ψ ∈ sphericalHarmonic 6 j,
      ‖dirStep 6 (j + 1) a ψ‖ ^ 2 ≤ selfZonalC j ^ 2 * ‖ψ‖ ^ 2) :
    ‖dirStep 6 j a φ‖ ^ 2 ≤ selfZonalC j ^ 2 * ‖φ‖ ^ 2 := by
  have hq := dirStep_mem j a φ
  refine HarmonicLadder.sq_le_of_adjoint (sq_nonneg _) ?_ (hu _ hq)
  rw [← real_inner_self_eq_norm_sq, inner_dirStep_left _ _ _ hq, ← sphereMul_symm,
    real_inner_comm, ← inner_dirStep_left _ _ _ hp, real_inner_comm]
  exact real_inner_le_norm _ _

/-- The zonal raising coefficient bounds the operator on the entire degree-j space. -/
theorem self_wh_raise {a : 𝔼} (ha : ‖a‖ = 1) (j : ℕ) {φ : 𝓛}
    (hp : φ ∈ sphericalHarmonic 6 j) :
    ‖dirStep 6 (j + 1) a φ‖ ^ 2 ≤ selfZonalC j ^ 2 * ‖φ‖ ^ 2 := by
  induction j generalizing φ with
  | zero =>
    rw [← (sphereMul_zero_dirStep a a hp hp).1, self_zonal_c_sq]
    have h := ((sphere_harmonicLadder ha).zero φ hp).2
    push_cast at h ⊢
    linarith only [h]
  | succ j ih =>
    have hd := wh_lower_of_raise (a := a) hp (fun _ h => ih h)
    have h := (sphere_harmonicLadder ha).identity6 (l := j) hp (dirStep_mem (j + 2) a φ)
      (dirStep_mem j a φ) (sphereMul_eq_dirStep_add (l := j) a hp).1
    change ‖dirStep 6 (j + 2) a φ‖ ^ 2 ≤ selfZonalC (j + 1) ^ 2 * ‖φ‖ ^ 2
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (j : ℝ) + 9)
    rw [h, ← mul_assoc, wh_raise_coeff]
    linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * (j : ℝ) + 5)]

/-- The lowering step from degree j + 1 has the same bound by adjointness. -/
theorem self_wh_lower {a : 𝔼} (ha : ‖a‖ = 1) (j : ℕ) {φ : 𝓛}
    (hp : φ ∈ sphericalHarmonic 6 (j + 1)) :
    ‖dirStep 6 j a φ‖ ^ 2 ≤ selfZonalC j ^ 2 * ‖φ‖ ^ 2 :=
  wh_lower_of_raise hp fun _ h => self_wh_raise ha j h

end HarmonicMap
