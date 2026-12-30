module

public import HarmonicMap.SixSphere.SelfWHOneCostSeries
public import HarmonicMap.SixSphere.SelfWHOneEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The weighted odd energy in angular degree one

III.4F.1 of `main.tex`. Apply the matrix lower bound in (WH4) using only upper
bounds for the height coefficients. The first output has degree two.
-/

public section

namespace HarmonicMap

private theorem wh_one_mixed_bound (c a b x y z : ℝ) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z ≤ a * x + b * y) :
    (0 ≤ 2 * (c * a * b) * x * y ∧
      2 * (c * a * b) * x * y ≤ c * a ^ 2 * x ^ 2 + c * b ^ 2 * y ^ 2) ∧
    c * z ^ 2 ≤ c * a ^ 2 * x ^ 2 + c * b ^ 2 * y ^ 2 + 2 * (c * a * b) * x * y := by
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · linarith only [mul_nonneg hc (sq_nonneg (a * x - b * y))]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz h 2) hc).trans_eq ?_
  ring

/-- The odd degree-one bound, before replacing the height and energy series by integrals. -/
theorem self_wh_one_matrix (x y : ℕ → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₀ : y 0 ≤ selfWHOneStep 2 * x 0)
    (h : ∀ i, y (i + 1) ≤ selfWHOneStep (2 * i + 3) * x i +
      selfWHOneStep (2 * i + 4) * x (i + 1))
    {P E M H : ℝ} (hp : HasSum (fun i => x i ^ 2) P)
    (he : HasSum (fun i => selfWRLambda (2 * i + 3) * x i ^ 2) E)
    (hm : HasSum (fun i => y i ^ 2) M)
    (hh : HasSum (fun i => selfWRLambda (2 * i + 2) * y i ^ 2) H) :
    60 * P + 10 * (P - x 0 ^ 2) ≤
      (7.0376 + 0.6763) * E - 58.24 * P - (7.0376 * (H - 6 * M) - 8.25 * M) := by
  let C := fun k => 7.0376 * (selfWRLambda k - 6) - 8.25
  let A := fun i => ((7.0376 + 0.6763) * selfWRLambda (2 * i + 3) - 58.24) * x i ^ 2
  let Y := fun i => C (2 * i + 2) * y i ^ 2
  let L := fun i => C (2 * i + 2) * selfWHOneStepSq (2 * i + 2) * x i ^ 2
  let R := fun i => C (2 * i + 4) * selfWHOneStepSq (2 * i + 3) * x i ^ 2
  have hA : HasSum A ((7.0376 + 0.6763) * E - 58.24 * P) := by
    refine ((he.mul_left _).sub (hp.mul_left _)).congr_fun fun i => ?_
    unfold A
    ring
  have hY : HasSum Y (7.0376 * (H - 6 * M) - 8.25 * M) := by
    refine (((hh.sub (hm.mul_left _)).mul_left _).sub (hm.mul_left _)).congr_fun fun i => ?_
    unfold Y C
    ring
  have hc (k : ℕ) (hk : 2 ≤ k) : 0 ≤ C k := self_wh_one_cost_nonneg k hk
  have hs (j : ℕ) : 0 ≤ selfWHOneStepSq j :=
    (sq_nonneg _).trans_eq (self_wh_one_step j).2.1
  have hl : 0 ≤ L := fun i =>
    mul_nonneg (mul_nonneg (hc (2 * i + 2) (by omega)) (hs _)) (sq_nonneg _)
  have hr : 0 ≤ R := fun i =>
    mul_nonneg (mul_nonneg (hc (2 * i + 4) (by omega)) (hs _)) (sq_nonneg _)
  let B := fun i => 2 * selfWHOneCoupling (2 * i + 3) * x i * x (i + 1)
  have hb (i : ℕ) : (0 ≤ B i ∧ B i ≤ R i + L (i + 1)) ∧
      Y (i + 1) ≤ R i + L (i + 1) + B i := by
    have hu := wh_one_mixed_bound _ _ _ _ _ _ (hc (2 * i + 4) (by omega))
      (self_wh_one_step (2 * i + 3)).1 (self_wh_one_step (2 * i + 4)).1
      (hx i) (hx (i + 1)) (hy (i + 1)) (h i)
    unfold Y L R B
    rw [show 2 * (i + 1) + 2 = 2 * i + 4 by omega,
      ← (self_wh_one_entries (2 * i + 3) (by omega)).2]
    rw [(self_wh_one_step _).2.1, (self_wh_one_step _).2.1] at hu
    exact hu
  have ht : (∑' i, x (i + 1) ^ 2) = P - x 0 ^ 2 := by
    linarith only [hp.summable.tsum_eq_zero_add, hp.tsum_eq]
  rw [← ht, ← hA.tsum_eq, ← hY.tsum_eq, ← hp.tsum_eq]
  refine self_wh_one_cost_series x A Y L R hp.summable hA.summable hY.summable hl hr
    (fun i => ?_) (fun i => (hb i).1) ?_ (fun i => (hb i).2)
  · dsimp only [A, L, R]
    rw [← (self_wh_one_entries (2 * i + 3) (by omega)).1]
    unfold C
    rw [show 2 * i + 3 - 1 = 2 * i + 2 by omega,
      show 2 * i + 3 + 1 = 2 * i + 4 by omega]
    ring
  change C 2 * y 0 ^ 2 ≤ C 2 * selfWHOneStepSq 2 * x 0 ^ 2
  rw [mul_assoc, ← (self_wh_one_step 2).2.1, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy 0) h₀ 2) (hc 2 le_rfl)

end HarmonicMap
