module

public import HarmonicMap.Defs.SelfWDFees
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounds and measurability for the degree-one costs

III.4E.4, (WH12) of `main.tex` lines 15458–15473. Each row has
constant costs at fixed σ and its upper endpoint belongs to that row.
-/

public section

namespace HarmonicMap

/-- Uniform bounds for the two costs at every squared height. -/
theorem self_wd_fee_bounds {σ : ℝ} (hs : 0 ≤ σ) (x : ℝ) :
    0 < selfWDHO x σ ∧ selfWDHO x σ ≤ 5 + 1.15 * σ ∧
    0 < selfWDHE x ∧ selfWDHE x ≤ 12 := by
  have ho : 0 < selfWDHO x σ ∧ selfWDHO x σ ≤ 5 + 1.15 * σ := by
    unfold selfWDHO
    split_ifs <;> constructor <;> linarith only [hs]
  refine ⟨ho.1, ho.2, ?_⟩
  unfold selfWDHE
  split_ifs <;> norm_num

/-- Both costs are measurable functions of signed height. -/
theorem self_wd_fee_measurable (σ : ℝ) :
    Measurable (fun z : ℝ => selfWDHO (z ^ 2) σ) ∧
    Measurable (fun z : ℝ => selfWDHE (z ^ 2)) := by
  have h (c : ℝ) : MeasurableSet {z : ℝ | z ^ 2 ≤ c} :=
    measurableSet_le (measurable_id.pow_const (2 : ℕ)) measurable_const
  unfold selfWDHO selfWDHE
  constructor
  · refine Measurable.ite (h 0.1) measurable_const ?_
    refine Measurable.ite (h 0.4) measurable_const ?_
    refine Measurable.ite (h 0.5) measurable_const ?_
    refine Measurable.ite (h 0.7) measurable_const ?_
    refine Measurable.ite (h 0.75) measurable_const ?_
    exact Measurable.ite (h 0.8) measurable_const measurable_const
  · refine Measurable.ite (h 0.1) measurable_const ?_
    exact Measurable.ite (h 0.5) measurable_const measurable_const

end HarmonicMap
