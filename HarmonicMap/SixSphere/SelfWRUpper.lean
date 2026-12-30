module

public import HarmonicMap.SixSphere.SelfWRRow
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Positivity

/-!
# Upper estimate for every parity truncation

III.4A.2–3, `main.tex` lines 13708–13817. Sum the rows in
the chosen parity and discard the nonpositive boundary term.
Only the three nonnegative series need an upper estimate.
-/

open Finset

public section

namespace HarmonicMap

/-- A truncation of the signed band form with the exact mass subtraction. -/
theorem self_wr_upper (F D Z : ℕ → ℝ)
    (hD : ∀ i, D i = ((i : ℝ) + 6) * selfZonalC i * F (i + 1) +
      (1 - (i : ℝ)) * selfZonalLower i * F (i - 1))
    (hZ : ∀ i, Z i = selfZonalC i * F (i + 1) + selfZonalLower i * F (i - 1))
    {S V L : ℝ} (hs : HasSum (fun j => D j ^ 2) S)
    (hv : HasSum (fun j => Z j ^ 2) V)
    (hl : HasSum (fun j => selfWRLambda j * F j ^ 2) L)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (E : ℝ) (r : ℕ) (h₀ : selfWRLower A B F r = 0) (n : ℕ) :
    (∑ i ∈ range n, selfWRBand A B C E F (2 * i + r)) ≤
      A * S + B * V + C * L - E * (∑ i ∈ range n, F (2 * i + r) ^ 2) := by
  let J := fun i => 2 * i + r
  let R := fun i => selfWRLower A B F (J i)
  have hd (i) : J (i + 1) = J i + 2 := by unfold J; omega
  have hb : (∑ i ∈ range n, (R i - R (i + 1))) ≤ 0 := by
    rw [sum_range_sub', show R 0 = 0 by simpa [R, J] using h₀]
    have hp : 0 ≤ R n := by unfold R selfWRLower; positivity
    exact sub_nonpos.mpr hp
  have hrow (i) : selfWRBand A B C E F (J i) =
      A * D (J i + 1) ^ 2 + B * Z (J i + 1) ^ 2 +
        C * (selfWRLambda (J i) * F (J i) ^ 2) - E * F (J i) ^ 2 + (R i - R (i + 1)) := by
    unfold R
    rw [hd, self_wr_row A B C E F D Z hD hZ]
  have ha := sum_le_hasSum ((range n).image fun i => J i + 1) (fun _ _ => sq_nonneg _) hs
  have hv' := sum_le_hasSum ((range n).image fun i => J i + 1) (fun _ _ => sq_nonneg _) hv
  have hl' := sum_le_hasSum ((range n).image J)
    (fun _ _ => mul_nonneg (by unfold selfWRLambda; positivity) (sq_nonneg _)) hl
  have hi : Function.Injective J := by intro i j h; unfold J at h; omega
  have hi' : Function.Injective (fun i => J i + 1) := by
    intro i j h
    exact hi (Nat.succ.inj h)
  rw [sum_image hi'.injOn] at ha hv'
  rw [sum_image hi.injOn] at hl'
  change (∑ i ∈ range n, selfWRBand A B C E F (J i)) ≤ _
  rw [sum_congr rfl (fun i _ => hrow i), sum_add_distrib]
  refine (add_le_of_nonpos_right hb).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum]
  exact sub_le_sub
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hA)
      (mul_le_mul_of_nonneg_left hv' hB)) (mul_le_mul_of_nonneg_left hl' hC)) le_rfl

end HarmonicMap
