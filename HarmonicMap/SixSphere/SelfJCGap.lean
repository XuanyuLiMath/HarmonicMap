module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two bounds for the axis products in (JC)

III.2B.2, `main.tex` lines 10989–11018. Select two weights in (AX1), one
for each affine bound. The lowering mass `L` is at most `4 n₂ / 21`,
which avoids dividing by the degree-two mass when it vanishes.
-/

public section

namespace HarmonicMap

/-- The gap in (JC) using the weighted cubic estimate from (AX1). -/
theorem self_jc_gap_weighted {B n n₂ n₄ L I₃ : ℝ}
    (hB : 0 ≤ B) (h₂ : 0 ≤ n₂) (h₄ : 0 ≤ n₄) (hn : B + n₂ + n₄ ≤ n)
    (hL : 0 ≤ L) (hL' : L ≤ 4 / 21 * n₂)
    (h₃ : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ) * ((n₂ + 7 * L) / 11) - (1 / δ - 1) * (32 / 143) * n₄ ≤ I₃) :
    20 * (Real.sqrt (B / 7) + Real.sqrt L) ^ 2 - 25 * I₃ ≤
      min (5.44 * n) (3.8 * n + 4.2 * B) := by
  let x := Real.sqrt (B / 7)
  let y := Real.sqrt L
  have hx : x ^ 2 = B / 7 := Real.sq_sqrt (by positivity)
  have hy : y ^ 2 = L := Real.sq_sqrt hL
  change 20 * (x + y) ^ 2 - 25 * I₃ ≤ _
  refine le_min ?_ ?_
  · have hm : 20 * (x + y) ^ 2 ≤ 5.44 * B + (20 + 400 / 18.08) * L := by
      linarith only [hx, hy, sq_nonneg (18.08 * x - 20 * y)]
    linarith only [hm, h₃ 0.508 (by norm_num) (by norm_num), hL', h₂, h₄, hn]
  · have hm : 20 * (x + y) ^ 2 ≤ 8 * B + (20 + 400 / 36) * L := by
      linarith only [hx, hy, sq_nonneg (36 * x - 20 * y)]
    linarith only [hm, h₃ 0.596 (by norm_num) (by norm_num), hL', h₂, h₄, hn]

end HarmonicMap
