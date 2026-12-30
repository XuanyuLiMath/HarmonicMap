module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transverse weights for adjacent angular degrees

III.2C.3, `main.tex` lines 11382–11436. The raising and lowering
coefficients and the tangential residual have total squared norm one.
The residual also determines the middle entry of (TM).
-/

public section

namespace HarmonicMap

/-- The three projection weights have unit squared norm, including degree zero. -/
theorem self_mode_weights (i p : ℕ) (hp : p ≤ i) :
    let q := Real.sqrt ((((i : ℝ) + 1 - p) * (i + 4 + p)) / ((2 * i + 4) * (2 * i + 6)))
    let u := Real.sqrt (((i : ℝ) + 1) / (2 * i + 6))
    let v := Real.sqrt (((i : ℝ) + 3) / (2 * i + 2))
    let r := Real.sqrt ((((i : ℝ) - p) * (i + 3 + p)) / ((2 * i + 2) * (2 * i + 4)))
    let t := Real.sqrt ((p : ℝ) * (p + 3) / (((i : ℝ) + 1) * (i + 3)))
    (q / u) ^ 2 + t ^ 2 + (r / v) ^ 2 = 1 := by
  intro q u v r t
  have hp' : (p : ℝ) ≤ i := by exact_mod_cast hp
  have h₀ := sub_nonneg.mpr hp'
  have h₁ : 0 < (i : ℝ) + 1 - p := sub_pos.mpr (hp'.trans_lt (lt_add_one _))
  unfold q u v r t
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Pairing the middle column of (TM) with the next unit vector gives its diagonal entry. -/
theorem self_mode_middle (i p : ℕ) (hp : p ≤ i) :
    let q := Real.sqrt ((((i : ℝ) + 1 - p) * (i + 4 + p)) / ((2 * i + 4) * (2 * i + 6)))
    let t := Real.sqrt ((p : ℝ) * (p + 3) / (((i : ℝ) + 1) * (i + 3)))
    let t' := Real.sqrt ((p : ℝ) * (p + 3) / (((i : ℝ) + 2) * (i + 4)))
    let c₀ := q * Real.sqrt (((i : ℝ) + 2) * (i + 3) / ((i + 1) * (i + 4)))
    t' * c₀ = q * t * (1 - 1 / ((i : ℝ) + 4)) := by
  intro q t t' c₀
  have hp' : (p : ℝ) ≤ i := by exact_mod_cast hp
  have h₁ : 0 < (i : ℝ) + 1 - p := sub_pos.mpr (hp'.trans_lt (lt_add_one _))
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have he : 1 - 1 / ((i : ℝ) + 4) = ((i : ℝ) + 3) / (i + 4) := by
    field_simp
    ring
  unfold c₀
  rw [mul_left_comm t' q, mul_assoc q t, mul_right_inj' hq.ne', he]
  unfold t t'
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

end HarmonicMap
