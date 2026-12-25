module

public import P2.Work_L0d
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# II.C.1: the convexity ratio `S₁²/S₂`

`main.tex` lines 3493–3509 (reverse–Hölder).  For the nine numbers `x_1,…,x_7,x_i,x_i`, the sums
`S₁ = ∑ w_j/(1+w_j t)`, `S₂ = ∑ (w_j/(1+w_j t))²` satisfy `S₁(t)²/S₂(t) ≥ k_i` (monotone, with
`S₁(0)²/S₂(0) = k_i`), hence `S₁² ≥ m S₂` for `m ≤ k_i`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `S₁(t) = ∑ w_k x_k/(1+x_k t)` with `w_i = 3`, `w_k = 1` (`k ≠ i`). -/
noncomputable def sOne (x : Fin 7 → ℝ) (i : Fin 7) (t : ℝ) : ℝ :=
  ∑ k, (if k = i then 3 else 1) * (x k / (1 + x k * t))

/-- `S₂(t) = ∑ w_k (x_k/(1+x_k t))²`. -/
noncomputable def sTwo (x : Fin 7 → ℝ) (i : Fin 7) (t : ℝ) : ℝ :=
  ∑ k, (if k = i then 3 else 1) * (x k / (1 + x k * t)) ^ 2

/-- `S₃(t) = ∑ w_k (x_k/(1+x_k t))³`. -/
noncomputable def sThree (x : Fin 7 → ℝ) (i : Fin 7) (t : ℝ) : ℝ :=
  ∑ k, (if k = i then 3 else 1) * (x k / (1 + x k * t)) ^ 3

/-- `S₂(t) > 0` for `t ≥ 0` (some `x_k > 0`). -/
theorem sTwo_pos (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    0 < sTwo x i t := by
  obtain ⟨k, _, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := x) (by rw [hsum]; norm_num)
  have hk : 0 < x k := (hx k).lt_of_ne (Ne.symm hk0)
  rw [sTwo]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · have : (0:ℝ) ≤ (if j = i then (3:ℝ) else 1) := by split <;> norm_num
    positivity
  · have hkt : (0:ℝ) < 1 + x k * t := by nlinarith [mul_nonneg hk.le ht]
    have hw : (0:ℝ) < (if k = i then (3:ℝ) else 1) := by split <;> norm_num
    exact mul_pos hw (by positivity)

/-- `S₂ ≥ 0`. -/
theorem sTwo_nonneg (i : Fin 7) (t : ℝ) : 0 ≤ sTwo x i t := by
  rw [sTwo]; refine Finset.sum_nonneg (fun j _ => ?_)
  have : (0:ℝ) ≤ (if j = i then (3:ℝ) else 1) := by split <;> norm_num
  positivity

/-- `S₁ ≥ 0`. -/
theorem sOne_nonneg (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) : 0 ≤ sOne x i t := by
  rw [sOne]; refine Finset.sum_nonneg (fun j _ => ?_)
  have hw : (0:ℝ) ≤ (if j = i then (3:ℝ) else 1) := by split <;> norm_num
  have hjt : (0:ℝ) < 1 + x j * t := by nlinarith [mul_nonneg (hx j) ht]
  exact mul_nonneg hw (div_nonneg (hx j) hjt.le)

/-- Cauchy–Schwarz: `S₂² ≤ S₁ S₃`. -/
theorem sTwo_sq_le (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    sTwo x i t ^ 2 ≤ sOne x i t * sThree x i t := by
  rw [sOne, sTwo, sThree]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun k => (if k = i then 3 else 1) * (x k / (1 + x k * t)) ^ 2)
    (f := fun k => (if k = i then 3 else 1) * (x k / (1 + x k * t)))
    (g := fun k => (if k = i then 3 else 1) * (x k / (1 + x k * t)) ^ 3)
    (fun k _ => ?_) (fun k _ => ?_) (fun k _ => ?_)
  · have hw : (0:ℝ) ≤ (if k = i then (3:ℝ) else 1) := by split <;> norm_num
    have hkt : (0:ℝ) < 1 + x k * t := by nlinarith [mul_nonneg (hx k) ht]
    exact mul_nonneg hw (div_nonneg (hx k) hkt.le)
  · have hw : (0:ℝ) ≤ (if k = i then (3:ℝ) else 1) := by split <;> norm_num
    have hkt : (0:ℝ) < 1 + x k * t := by nlinarith [mul_nonneg (hx k) ht]
    exact mul_nonneg hw (pow_nonneg (div_nonneg (hx k) hkt.le) 3)
  · exact le_of_eq (by ring)

end HarmonicMap
