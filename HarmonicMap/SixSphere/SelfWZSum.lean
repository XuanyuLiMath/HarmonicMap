module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Combining the high angular terms

III.4G.4 of `main.tex`. The adjacent and the two high strong terms
retain their original signs when returned to (4C.3)–(4C.5).
-/

public section

namespace HarmonicMap

/-- After (WH12), the two costs on degree two and the higher reserves cancel. -/
theorem self_wz_sum {T Z Q U W O R F D C X Y H S B J L P V A G K : ℝ}
    (ha : T - Z + Q + U + W + O ≤ R + F + D + C)
    (hh : |X| + |Y| + D + H ≤ S + B + U + W)
    (hd : |J| + L ≤ P + V) (hl : L = A + F + B)
    (hc : P + V = G + Q + O + H + K) :
    T - Z - G - K + A ≤ R + C + S + X + Y + J := by
  linarith only [ha, hh, hd, hl, hc, neg_le_abs X, neg_le_abs Y, neg_le_abs J]

/-- Charge the complete first mode to the same comparison, using (RE11). -/
theorem self_wz_merge {T Z G K A R C S X Y J E M U V H D B F P W : ℝ}
    (ha : T - Z - G - K + A ≤ R + C + S + X + Y + J)
    (hl : G + Z + E + K ≤ T + M + U + V + H + D + B + F + P + W) :
    E + A ≤ R + C + S + (M + X) + (U + V + Y) + J + H + D + B + F + P + W := by
  linarith only [ha, hl]

end HarmonicMap
