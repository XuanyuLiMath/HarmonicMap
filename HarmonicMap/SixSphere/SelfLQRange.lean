module

public import HarmonicMap.Defs.SelfLQ
import Mathlib.Tactic.Linarith

/-!
# Positive floors and diagonal reserves in (FI2)

III.7B.1 of `main.tex`. The range for c follows from
the bound on the spread. Both floors exceed their
constant-mode counterparts.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Both pairs of floors are ordered, and the claimed high reserves are available. -/
theorem self_lq_range {p g δ c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hd : 0 ≤ δ) (hc : c ≤ 3) :
    let y := selfLQY p g δ c
    let z := selfLQZ p g δ c
    0 < selfLQAY p g δ c ∧ selfLQAY p g δ c ≤ y ∧
    0 < selfLQAZ p g δ c ∧ selfLQAZ p g δ c ≤ z ∧
    y + 2 ≤ selfLPD 63 23.7 p g δ c ∧ z + 2 ≤ selfLPD 49 18.8 p g δ c ∧
    z + 8 ≤ selfLPD 55 18.8 p g δ c := by
  have h := mul_le_mul_of_nonneg_right hc (add_nonneg hg hd)
  dsimp only [selfLQAY, selfLQAZ, selfLQY, selfLQZ, selfLPA, selfLPD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hp, hp', hg, hd, h]

end HarmonicMap
