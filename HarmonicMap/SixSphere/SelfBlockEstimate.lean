module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Option

/-!
# Combining the transverse block estimates

III.2C.3, `main.tex` lines 11419–11442. Include the tangential
complement as one extra summand in the Cauchy–Schwarz inequality.
-/

open Finset

public section

namespace HarmonicMap

/-- A common bound on the transverse blocks and their complement bounds the full pairing. -/
theorem self_block_estimate (s : Finset ℕ) {C a b c : ℝ} {u v f : ℕ → ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ p ∈ s, 0 ≤ u p) (hv : ∀ p ∈ s, 0 ≤ v p)
    (hf : ∀ p ∈ s, |f p| ≤ C * Real.sqrt (u p) * Real.sqrt (v p))
    (hc : |c| ≤ C * Real.sqrt a * Real.sqrt b) :
    |(∑ p ∈ s, f p) + c| ≤
      C * Real.sqrt ((∑ p ∈ s, u p) + a) * Real.sqrt ((∑ p ∈ s, v p) + b) := by
  have hu₂ : (∑ p ∈ s, Real.sqrt (u p) ^ 2) = ∑ p ∈ s, u p :=
    sum_congr rfl fun p hp => Real.sq_sqrt (hu p hp)
  have hv₂ : (∑ p ∈ s, Real.sqrt (v p) ^ 2) = ∑ p ∈ s, v p :=
    sum_congr rfl fun p hp => Real.sq_sqrt (hv p hp)
  have hs := Real.sum_mul_le_sqrt_mul_sqrt (insertNone s)
    (fun p => Real.sqrt (p.elim a u)) (fun p => Real.sqrt (p.elim b v))
  simp only [sum_insertNone, Option.elim_none, Option.elim_some, Real.sq_sqrt ha,
    Real.sq_sqrt hb, hu₂, hv₂] at hs
  rw [add_comm _ c, add_comm _ a, add_comm _ b, mul_assoc]
  refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs hC))
  rw [mul_add, mul_sum]
  refine add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_))
  · rw [← mul_assoc]
    exact hc
  · rw [← mul_assoc]
    exact hf p hp

end HarmonicMap
