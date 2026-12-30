module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two-row Gram determinant in (XO)

III.4D.2, `main.tex` lines 14963–14983. Clearing the positive
denominator gives a cubic. Its quadratic remainder about one half
is bounded below by 0.940363 times the squared displacement.
-/

public section

namespace HarmonicMap

/-- The diagonal gaps are positive and their product controls the squared cross term. -/
theorem self_xo_gram {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let d := (1 - t) / (1 - 0.30 * t)
    let g := 0.391 + 0.292 * t
    let h := (0.477 + 0.691 * t) * d
    0 < 1 - g ∧ 0 < 1 - h ∧ 0.773 * t * d ≤ (1 - g) * (1 - h) := by
  intro d g h
  have hp : 0 < 1 - 0.30 * t := by linarith only [ht']
  have hg : 0 < 1 - g := by unfold g; linarith only [ht']
  have hd : d * (1 - 0.30 * t) = 1 - t := div_mul_cancel₀ _ hp.ne'
  have hc : 0 < 0.318507 - 1.238742 * t + 1.343907 * t ^ 2 - 0.201772 * t ^ 3 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg (t - 0.5)),
      sq_nonneg (t - 0.5), sq_nonneg (t - 0.525)]
  have he : ((1 - g) * (1 - h) - 0.773 * t * d) * (1 - 0.30 * t) =
      0.318507 - 1.238742 * t + 1.343907 * t ^ 2 - 0.201772 * t ^ 3 := by
    rw [sub_mul, mul_assoc (1 - g), sub_mul 1 h]
    unfold h
    rw [mul_assoc (0.477 + 0.691 * t), hd, mul_assoc (0.773 * t), hd]
    unfold g
    ring
  have hs : 0.773 * t * d < (1 - g) * (1 - h) :=
    sub_pos.mp ((mul_pos_iff_of_pos_right hp).mp (he.symm ▸ hc))
  have hn : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht') hp.le
  have hx : 0 ≤ 0.773 * t * d := mul_nonneg (mul_nonneg (by norm_num) ht) hn
  exact ⟨hg, (mul_pos_iff_of_pos_left hg).mp (hx.trans_lt hs), hs.le⟩

end HarmonicMap
