module

public import HarmonicMap.SixSphere.SelfZonalBasic
public import HarmonicMap.SixSphere.SelfZonalSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass in the derivative expansion

III.2D.3, `main.tex` lines 11728–11776, (2D.5). Pair each normalized
derivative row with the corresponding height row. Their mixed terms
cancel, leaving complementary fractions of the input squares.
-/

public section

namespace HarmonicMap

private theorem second_mass_left (i : ℕ) :
    ((i : ℝ) * selfZonalC i / Real.sqrt (i * (i + 5 : ℝ))) ^ 2 + selfZonalC i ^ 2 =
      (i + 1 : ℝ) / (2 * i + 7) := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), self_zonal_c_sq]
  cases i with
  | zero => norm_num
  | succ i =>
    push_cast
    field_simp
    ring

private theorem second_mass_right (i : ℕ) :
    (((i : ℝ) + 6) * selfZonalC i / Real.sqrt ((i + 1 : ℝ) * (i + 6))) ^ 2 +
      selfZonalC i ^ 2 = (i + 5 : ℝ) / (2 * i + 5) := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), self_zonal_c_sq]
  field_simp
  ring

private theorem second_mass_pair (i : ℕ) (x y c d : ℝ) :
    let l := Real.sqrt (((i : ℝ) + 1) * (i + 6))
    ((-((i : ℝ) + 1) * d * y + (i + 6) * c * x) / l) ^ 2 + (d * y + c * x) ^ 2 =
      ((((i : ℝ) + 1) * d / l) ^ 2 + d ^ 2) * y ^ 2 +
        ((((i : ℝ) + 6) * c / l) ^ 2 + c ^ 2) * x ^ 2 := by
  intro l
  have hl : l ^ 2 = ((i : ℝ) + 1) * (i + 6) := Real.sq_sqrt (by positivity)
  simp only [div_pow, hl]
  field_simp
  ring

/-- The series of normalized row squares in (2D.5) is the mass of the
derivative minus its mass after multiplication by height. -/
theorem self_zonal_second_mass {D Z R : ℕ → ℝ} {S V : ℝ}
    (hD : HasSum (fun i => D i ^ 2) S) (hZ : HasSum (fun i => Z i ^ 2) V)
    (hz : ∀ i, Z i = selfZonalC i * D (i + 1) + selfZonalLower i * D (i - 1))
    (hr : ∀ i, R (i + 1) = -((i : ℝ) + 1) * selfZonalC (i + 1) * D (i + 2) +
      ((i : ℝ) + 6) * selfZonalC i * D i) :
    HasSum (fun i => R (i + 1) ^ 2 / (((i : ℝ) + 1) * (i + 6))) (S - V) := by
  let A : ℕ → ℝ := fun
    | 0 => 0
    | i + 1 => (i : ℝ) * selfZonalC i / Real.sqrt ((i : ℝ) * (i + 5))
  let B : ℕ → ℝ := fun
    | 0 | 1 => 0
    | i + 2 => ((i : ℝ) + 6) * selfZonalC i / Real.sqrt ((i + 1 : ℝ) * (i + 6))
  let H : ℕ → ℝ := fun
    | 0 | 1 => 0
    | i + 2 => R (i + 1) / Real.sqrt ((i + 1 : ℝ) * (i + 6))
  have hA (i : ℕ) : A (i + 1) ^ 2 + selfZonalC i ^ 2 = (i + 1 : ℝ) / (2 * i + 7) :=
    second_mass_left i
  have hB (i : ℕ) : B (i + 2) ^ 2 + selfZonalC i ^ 2 = (i + 5 : ℝ) / (2 * i + 5) :=
    second_mass_right i
  have hs : HasSum (fun i => H i ^ 2) (S - V) := by
    refine self_zonal_series (A := A) (B := B) (C := selfZonalC) hD hZ ?_ ?_ ?_ ?_ ?_
    · simp [H, A]
    · simp [H, A, hz, selfZonalLower]
    · intro i
      rw [hz, selfZonalLower, Nat.add_sub_cancel]
      have he : A (i + 2) = ((i : ℝ) + 1) * selfZonalC (i + 1) /
          Real.sqrt ((i + 1 : ℝ) * (i + 6)) := by
        change ((i + 1 : ℕ) : ℝ) * selfZonalC (i + 1) /
          Real.sqrt (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) + 5)) = _
        rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 5 = 6 by norm_num]
      have hh : H (i + 2) = R (i + 1) / Real.sqrt ((i + 1 : ℝ) * (i + 6)) := rfl
      rw [hh, hr, he]
      exact second_mass_pair i (D i) (D (i + 2)) (selfZonalC i) (selfZonalC (i + 1))
    · rw [add_assoc, hB 0]
      norm_num [A]
    · intro i
      rw [hA, hB (i + 1)]
      push_cast
      field_simp
      ring
  have ht := (hasSum_nat_add_iff' 2).mpr hs
  have hzero : (∑ i ∈ Finset.range 2, H i ^ 2) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    change (0 : ℝ) ^ 2 + 0 ^ 2 = 0
    norm_num
  rw [hzero, sub_zero] at ht
  refine ht.congr_fun fun i => ?_
  change _ = (R (i + 1) / Real.sqrt ((i + 1 : ℝ) * (i + 6))) ^ 2
  rw [div_pow, Real.sq_sqrt (by positivity)]

end HarmonicMap
