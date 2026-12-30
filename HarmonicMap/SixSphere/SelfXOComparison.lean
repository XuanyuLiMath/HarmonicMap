module

public import HarmonicMap.SixSphere.SelfXODual
public import HarmonicMap.SixSphere.SelfXOGram
public import HarmonicMap.SixSphere.SelfXOGramRows
public import HarmonicMap.SixSphere.SelfXOGramCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two rows for the weak remainders

III.4D.2 of `main.tex`. The dual estimate uses the two diagonal
bounds, the upper bound on the square of the cross term, and
the determinant certificate in the same ratio t.
-/

public section

namespace HarmonicMap

/-- The quadratic estimate in the norms of the two strong profiles and the strong moment. -/
theorem self_xo_comparison {l t A B : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : A ^ 2 = l * (1 - 1.63 * l))
    (hb : B ^ 2 = 0.369 ^ 2 * (1 - 1.63 * l) ^ 2 * t) (u w X : ℝ) :
    let d := (1 - t) / (1 - 0.30 * t)
    7.94 * (A * (u + 0.20 * X) + B * w) ^ 2 +
      14.8 * d * (B * (u + 0.102 * X) + A * w) ^ 2 ≤
        2.2 * u ^ 2 + 2.6 * w ^ 2 + 0.30 * X ^ 2 := by
  intro d
  obtain ⟨hg, hh, hd⟩ := self_xo_gram ht ht'
  obtain ⟨hp, hq⟩ := self_xo_gram_rows hl hl' ht ht' ha hb
  have hc := self_xo_gram_cross hl hl' ht ht' ha hb
  have hn : 0 ≤ 14.8 * d :=
    mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr ht') (by linarith only [ht']))
  have h₁ := sub_le_sub_left hp 1
  have h₂ := sub_le_sub_left hq 1
  have h₃ := hc.trans (hd.trans (mul_le_mul h₁ h₂ hh.le (hg.le.trans h₁)))
  have h := self_xo_dual (by norm_num : (0 : ℝ) < 7.94) hn A B (0.20 * A) B A (0.102 * B)
    (sub_pos.mp (hg.trans_le h₁)) h₃ u w X
  exact le_trans (le_of_eq (by ring)) h

end HarmonicMap
