module

public import HarmonicMap.Defs.SelfLK
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two mixed terms in (EV5)

III.6B.2 of `main.tex`. The first two squares of (FE1) control
the fourth and sixth modes. The entire coefficient W is available
for these two squares.
-/

public section

namespace HarmonicMap

private theorem lk_complete {w : ℝ} (hw : 0 < w) (c n t : ℝ) :
    -(c ^ 2 / w) * n ^ 2 ≤ w * t ^ 2 + 2 * n * (c * t) := by
  field_simp
  linarith only [sq_nonneg (w * t + c * n)]

private theorem lk_squares {a d w : ℝ} (ha : 0 < a) (hd : 0 < d) (hw : 0 < w)
    (e u v n x y : ℝ) :
    let g := (u + v * (e / d)) ^ 2 / a ^ 2 + v ^ 2 / d ^ 2
    (-(g / w)) * n ^ 2 ≤
      w * ((a * x) ^ 2 + (d * y - e * x) ^ 2) + 2 * n * (u * x + v * y) := by
  intro g
  let r := (u + v * (e / d)) / a
  let s := v / d
  have h : u * x + v * y = r * (a * x) + s * (d * y - e * x) := by
    unfold r s
    field_simp
    ring
  have hg : g = r ^ 2 + s ^ 2 := by unfold r s g; rw [div_pow, div_pow]
  rw [hg, h, add_div]
  linarith only [lk_complete hw r n (a * x), lk_complete hw s n (d * y - e * x)]

/-- The correction G/W for the second diagonal entry in (EV5). -/
theorem self_lk_absorb {L b n x y S : ℝ} (hw : 0 < selfLKW L b)
    (hs : (selfZonalA 4 * x) ^ 2 + (selfZonalA 6 * y - selfZonalD 6 * x) ^ 2 ≤ S) :
    -(selfLKG L b / selfLKW L b) * n ^ 2 ≤
      selfLKW L b * S + 2 * n * (selfLKFour L b * x + selfLKSix * y) := by
  have ha : 0 < selfZonalA 4 := by unfold selfZonalA; positivity
  have hd : 0 < selfZonalA 6 := by unfold selfZonalA; positivity
  exact (lk_squares ha hd hw (selfZonalD 6) (selfLKFour L b) selfLKSix n x y).trans
    (add_le_add (mul_le_mul_of_nonneg_left hs hw.le) le_rfl)

end HarmonicMap
