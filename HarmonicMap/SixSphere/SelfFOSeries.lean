module

public import HarmonicMap.SixSphere.SelfFOFinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Summing the odd rows

III.5D.4 of `main.tex`. Restore the degree-three cost once, and use
the sign of the remaining rows to pass to the infinite sum.
-/

public section

namespace HarmonicMap

/-- The coefficient estimate with arbitrary sums of mass, radial mass,
excess radial energy and round weights. -/
theorem self_fo_series {x g : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hg : 0 ≤ g)
    (F : ℕ → ℝ) (hf : F 1 = 0) {S T U W : ℝ}
    (hs : HasSum (fun i => F (2 * i + 3) ^ 2) S)
    (ht : HasSum (fun i => selfZonalH F (2 * i + 3) ^ 2) T)
    (hu : HasSum (fun i : ℕ => ((2 * (i : ℝ) + 5) * (2 * i + 8) - 18) *
      selfZonalH F (2 * i + 5) ^ 2) U)
    (hw : HasSum (fun i => selfFOWeight (2 * i + 3) * F (2 * i + 3) ^ 2) W) :
    (2.522 + (selfXOQ g + selfFOH g)) * S + (0.84 + 0.38 * g) * F 3 ^ 2 ≤
      (10.59 - 5.76 * x) * T + 6.35 * U + (g + 0.03 + 0.075 * x) * W := by
  let q := selfXOQ g + selfFOH g
  let D := (10.59 - 5.76 * x) * T + 6.35 * U + (g + 0.03 + 0.075 * x) * W
  let C := (2.522 + q) * S + (0.84 + 0.38 * g) * F 3 ^ 2
  have hu' : HasSum (fun i : ℕ => ((2 * (i : ℝ) + 3) * (2 * i + 6) - 18) *
      selfZonalH F (2 * i + 3) ^ 2) U := by
    rw [← hasSum_nat_add_iff' 1]
    norm_num [Finset.sum_range_one]
    refine hu.congr_fun fun i => ?_
    rw [show 2 * (i + 1) + 3 = 2 * i + 5 by omega]
    ring
  have hh : HasSum (fun i => selfFORow x g q F (2 * i + 3)) (D - C) := by
    have h₁ := ((ht.mul_left (10.59 - 5.76 * x)).add
      (hu'.mul_left 6.35)).add (hw.mul_left (g + 0.03 + 0.075 * x))
    have h₂ := (hs.mul_left (2.522 + q)).add
      (hasSum_ite_eq (0 : ℕ) ((0.84 + 0.38 * g) * F 3 ^ 2))
    refine (h₁.sub h₂).congr_fun fun i => ?_
    dsimp only [selfFORow, selfFOA, selfFOC]
    by_cases hi : i = 0
    · subst i
      norm_num
      ring
    · simp only [ite_eq_right hi,
        ite_eq_right (show 2 * i + 3 ≠ 3 by omega)]
      push_cast
      ring
  have h₀ : 0 ≤ ∑ i ∈ Finset.range 5, selfFORow x g q F (2 * i + 3) := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceMul, Nat.reduceAdd, selfFOForm] using self_fo_finite hx hx' hg F hf
  have hv := (hasSum_nat_add_iff' 5).mpr hh
  have hn : 0 ≤ D - C - ∑ i ∈ Finset.range 5, selfFORow x g q F (2 * i + 3) := by
    rw [← hv.tsum_eq]
    exact tsum_nonneg fun i => self_fo_tail hx hx' hg F (by omega)
  exact sub_nonneg.mp (le_trans h₀ (sub_nonneg.mp hn))

end HarmonicMap
