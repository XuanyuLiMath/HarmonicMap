module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Regularized profiles for the target rotation

III.2A.2, `main.tex` lines 10572–10602, and III.2B, lines 11094–11134.
Replace the radius in the denominator by a positive fourth root. The
resulting profile is smooth at both poles and has a bounded coefficient
in the weighted height derivative.
-/

open scoped ContDiff

public section

namespace HarmonicMap

/-- Smoothness and the exact weighted derivative for a regularized target profile. -/
theorem self_target_regularize {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) {ε : ℝ} (hε : 0 < ε) :
    let s := fun t : ℝ => 1 - t ^ 2
    let H := fun t => Real.sqrt (Real.sqrt (s t ^ 2 + ε))
    let w := fun t => d t / H t
    ContDiff ℝ ∞ w ∧ ∀ t, s t * deriv w t - 3 * t * w t =
      (s t * deriv d t - (3 - s t ^ 2 / (s t ^ 2 + ε)) * t * d t) / H t := by
  intro s H w
  let q := fun t => s t ^ 2 + ε
  have hp (t : ℝ) : 0 < q t := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hr (t : ℝ) : 0 < Real.sqrt (q t) := Real.sqrt_pos.mpr (hp t)
  have hH (t : ℝ) : 0 < H t := Real.sqrt_pos.mpr (hr t)
  have hs : ContDiff ℝ ∞ s := contDiff_const.sub (contDiff_id.pow 2)
  have hq : ContDiff ℝ ∞ q := (hs.pow 2).add contDiff_const
  have hc : ContDiff ℝ ∞ H :=
    (hq.sqrt fun t => (hp t).ne').sqrt fun t => (hr t).ne'
  refine ⟨hd.div hc (fun t => (hH t).ne'), fun t => ?_⟩
  have ds : HasDerivAt s (-(2 * t)) t := by
    simpa [s] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
  have dq : HasDerivAt q (2 * s t * (-(2 * t))) t := by
    simpa [q] using (ds.fun_pow 2).fun_add (hasDerivAt_const t ε)
  have h₂ : H t ^ 2 = Real.sqrt (q t) := Real.sq_sqrt (hr t).le
  have h₄ : s t ^ 2 + ε = H t ^ 4 := by
    rw [show H t ^ 4 = (H t ^ 2) ^ 2 by ring, h₂, Real.sq_sqrt (hp t).le]
  have dH : HasDerivAt H (2 * s t * (-(2 * t)) / (2 * H t ^ 2) / (2 * H t)) t := by
    rw [h₂]
    exact (dq.sqrt (hp t).ne').sqrt (hr t).ne'
  have h₀ := (hH t).ne'
  have dw := ((hd.differentiable (by simp)) t).hasDerivAt.fun_div dH h₀
  unfold w
  rw [dw.deriv, h₄]
  field_simp
  ring

/-- The regularized radius dominates the radius and the derivative coefficient
lies between zero and three. -/
theorem self_target_regularize_bound {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    Real.sqrt s ≤ Real.sqrt (Real.sqrt (s ^ 2 + ε)) ∧
      0 ≤ 3 - s ^ 2 / (s ^ 2 + ε) ∧ 3 - s ^ 2 / (s ^ 2 + ε) ≤ 3 := by
  have hp : 0 < s ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have he : s ^ 2 ≤ s ^ 2 + ε := le_add_of_nonneg_right hε.le
  refine ⟨Real.sqrt_le_sqrt ?_, sub_nonneg.mpr ?_, sub_le_self _ (div_nonneg (sq_nonneg _) hp.le)⟩
  · exact (Real.sqrt_sq hs).symm.trans_le (Real.sqrt_le_sqrt he)
  · exact ((div_le_one hp).mpr he).trans (by norm_num)

end HarmonicMap
