module

public import HarmonicMap.Defs.SelfLT
import Mathlib.Tactic.Linarith

/-!
# Adding the signed costs of the three angular columns

III.6B.3 of `main.tex`. The cross term is signed. The
fixed and varying costs each carry a quarter, including
on the six coordinates of the tangential column.
-/

public section

namespace HarmonicMap

/-- Sum the two source bounds without applying absolute values to the mixed terms. -/
theorem self_lt_join {F G H X Y Z f g h x y z : ℝ} {A B C U V W : Fin 6 → ℝ}
    (ha : -F / 4 + G - H / 4 ≤ X + Y + Z)
    (hb : -f / 4 + g - h / 4 ≤ x + y + z)
    (hc : ∀ i, -A i / 4 + B i - C i / 4 ≤ U i + V i + W i) :
    -(F + f + ∑ i, A i) / 4 + (G + g + ∑ i, B i) - (H + h + ∑ i, C i) / 4 ≤
      (X + x + ∑ i, U i) + (Y + y + ∑ i, V i) + (Z + z + ∑ i, W i) := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_neg_distrib] at ht
  linarith only [ha, hb, ht]

end HarmonicMap
