module

public import HarmonicMap.SixSphere.SelfWHOneSeries
import Mathlib.Tactic.Linarith

/-!
# Summing the diagonal and mixed height costs

III.4F.1 of `main.tex`. In (WH4) the first even output has only a lowering term.
Every other output has contributions from two adjacent odd degrees.
-/

public section

namespace HarmonicMap

private theorem wh_one_diag_nonneg (i : ℕ) : 0 ≤ selfWHOneDiagonal (2 * i + 3) := by
  obtain ⟨hp, h⟩ := self_wh_one_pivots i
  have hu := (self_wh_one_pivots (i + 1)).1
  rw [show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by omega] at hu
  have he := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h) hu
  split_ifs at he <;> linarith only [he, hp]

/-- The comparison matrix bounds the loss from height multiplication, with its first row
separated. The two nonnegative parts of the diagonal loss also control the mixed series. -/
theorem self_wh_one_cost_series (x A Y L R : ℕ → ℝ) (hx : Summable (fun i => x i ^ 2))
    (ha : Summable A) (hy : Summable Y) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    let D := fun i => selfWHOneDiagonal (2 * i + 3) * x i ^ 2
    let B := fun i => 2 * selfWHOneCoupling (2 * i + 3) * x i * x (i + 1)
    (∀ i, A i - L i - R i = D i) →
    (∀ i, 0 ≤ B i ∧ B i ≤ R i + L (i + 1)) →
    Y 0 ≤ L 0 →
    (∀ i, Y (i + 1) ≤ R i + L (i + 1) + B i) →
    60 * (∑' i, x i ^ 2) + 10 * (∑' i, x (i + 1) ^ 2) ≤
      (∑' i, A i) - ∑' i, Y i := by
  intro D B hD hB h₀ hY
  have hd (i : ℕ) : 0 ≤ D i := mul_nonneg (wh_one_diag_nonneg i) (sq_nonneg _)
  have sl : Summable L := .of_nonneg_of_le hl
    (fun i => by linarith only [show 0 ≤ R i from hr i, hD i, hd i]) ha
  have sr : Summable R := .of_nonneg_of_le hr
    (fun i => by linarith only [show 0 ≤ L i from hl i, hD i, hd i]) ha
  have sd : HasSum D ((∑' i, A i) - (∑' i, L i) - ∑' i, R i) :=
    ((ha.hasSum.sub sl.hasSum).sub sr.hasSum).congr_fun fun i => (hD i).symm
  have sl' := (summable_nat_add_iff 1).mpr sl
  have sb : Summable B := .of_nonneg_of_le (fun i => (hB i).1)
    (fun i => (hB i).2) (sr.add sl')
  have h := self_wh_one_series x hx sd.summable sb
  change _ ≤ (∑' i, D i) - ∑' i, B i at h
  rw [sd.tsum_eq] at h
  have ht := ((summable_nat_add_iff 1).mpr hy).tsum_le_tsum hY ((sr.add sl').add sb)
  rw [(sr.add sl').tsum_add sb, sr.tsum_add sl'] at ht
  linarith only [h, ht, h₀, hy.tsum_eq_zero_add, sl.tsum_eq_zero_add]

end HarmonicMap
