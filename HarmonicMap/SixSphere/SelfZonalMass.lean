module

public import HarmonicMap.SixSphere.SelfZonalBasic
public import HarmonicMap.SixSphere.SelfZonalSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass of the zonal two-step differences

III.2D.3, `main.tex` lines 11662–11776, (2D.4). Pair each difference
with the intervening height coefficient. Their mixed terms cancel,
and the two contributions of each original square add to one.
-/

public section

namespace HarmonicMap

/-- Square of the positive diagonal coefficient in (2D.4). -/
theorem self_zonal_a_sq (j : ℕ) : selfZonalA j ^ 2 =
    ((j + 3 : ℝ) * (j + 4)) / ((2 * j + 3) * (2 * j + 5)) := by
  unfold selfZonalA
  exact Real.sq_sqrt (by positivity)

/-- Square of the two-step coefficient, including the first two degrees. -/
theorem self_zonal_d_sq (j : ℕ) : selfZonalD j ^ 2 =
    ((j : ℝ) * (j - 1 : ℝ)) / ((2 * j + 1) * (2 * j + 3)) := by
  unfold selfZonalD
  apply Real.sq_sqrt
  cases j with
  | zero => norm_num
  | succ j =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    positivity

private theorem zonal_mixed (i : ℕ) :
    selfZonalA (i + 2) * selfZonalD (i + 2) = selfZonalC i * selfZonalC (i + 1) := by
  have hA : 0 ≤ selfZonalA (i + 2) := Real.sqrt_nonneg _
  have hD : 0 ≤ selfZonalD (i + 2) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (mul_nonneg hA hD)
    (mul_nonneg (self_zonal_c_pos i).le (self_zonal_c_pos (i + 1)).le)).mp
  rw [mul_pow, mul_pow, self_zonal_a_sq, self_zonal_d_sq, self_zonal_c_sq,
    self_zonal_c_sq, div_mul_div_comm, div_mul_div_comm]
  push_cast
  congr 1 <;> ring

private theorem zonal_weights (i : ℕ) :
    (selfZonalA (i + 1) ^ 2 + selfZonalC i ^ 2) +
      (selfZonalD (i + 3) ^ 2 + selfZonalC (i + 1) ^ 2) = 1 := by
  rw [self_zonal_a_sq, self_zonal_c_sq, self_zonal_d_sq, self_zonal_c_sq]
  push_cast
  field_simp
  ring

/-- The squared differences sum to the original mass minus the mass after
multiplication by height. -/
theorem self_zonal_mass {F Z : ℕ → ℝ} {S V : ℝ}
    (hF : HasSum (fun i => F i ^ 2) S) (hZ : HasSum (fun i => Z i ^ 2) V)
    (hz : ∀ i, Z i = selfZonalC i * F (i + 1) + selfZonalLower i * F (i - 1)) :
    HasSum (fun i => selfZonalH F i ^ 2) (S - V) := by
  refine self_zonal_series (A := selfZonalA) (B := selfZonalD) (C := selfZonalC)
    hF hZ ?_ ?_ ?_ ?_ zonal_weights
  · norm_num [selfZonalH, selfZonalD]
  · norm_num [selfZonalH, selfZonalD, hz, selfZonalLower]
  · intro i
    rw [selfZonalH, hz, selfZonalLower, Nat.add_sub_cancel, Nat.add_sub_cancel]
    linarith only [congrArg (fun r => r * F i * F (i + 2)) (zonal_mixed i)]
  · rw [self_zonal_a_sq, self_zonal_d_sq, self_zonal_c_sq]
    norm_num

end HarmonicMap
