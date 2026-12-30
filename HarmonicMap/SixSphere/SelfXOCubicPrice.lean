module

public import HarmonicMap.SixSphere.SelfXOCauchy
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two charges on the cubic coefficient

III.4D.3 of `main.tex`. The zonal moment H is the pairing
with the monic cubic, after removing the linear term. Its norm
is measured in terms of the unit cubic coefficient o.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stated once for its uses here and in `SelfHTFrobenius`. -/
theorem self_xo_inner_charge (H w : E) : ⟪H, w⟫ ^ 2 ≤ ‖H‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm H w) 2

/-- The part of the bracket proportional to the weak moment. -/
theorem self_xo_cubic_reserve {α : ℝ} (hl : α ^ 2 ≤ 0.10)
    (v : ℝ) (b H o : E) (hh : ‖H‖ ^ 2 ≤ 4 / 693 * ‖o‖ ^ 2)
    {σ : ℝ} (hσ : 12 * ‖b‖ ^ 2 ≤ σ) :
    0 ≤ 6 * v ^ 2 + α * (429.375 * v) * ⟪H, b⟫ + 0.38 * σ * ‖o‖ ^ 2 := by
  have hs : 0 ≤ σ := le_trans (by positivity) hσ
  refine self_xo_young (by positivity) (by positivity) ?_
  have hb : ⟪H, b⟫ ^ 2 ≤ (4 / 693 * ‖o‖ ^ 2) * (σ / 12) :=
    (self_xo_inner_charge H b).trans
      (mul_le_mul hh (by linarith only [hσ]) (sq_nonneg _) (by positivity))
  have h := mul_le_mul hl hb (sq_nonneg _) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg v),
    show 0 ≤ v ^ 2 * σ * ‖o‖ ^ 2 by positivity]

/-- The remaining bracket is paid for by 0.84 times the cubic mass. -/
theorem self_xo_cubic_rest {R c d : ℝ} (hr : 0 ≤ R)
    (hc : |c| ≤ 3.1 * Real.sqrt R) (hd : |d| ≤ 255 * Real.sqrt R)
    (α : ℝ) (b v H o : E) (hh : ‖H‖ ^ 2 ≤ 4 / 693 * ‖o‖ ^ 2) :
    0 ≤ 0.84 * ‖o‖ ^ 2 + α * ⟪H, c • b + d • v⟫ +
      α ^ 2 * R / (693 * 0.84) * (3.1 * ‖b‖ + 255 * ‖v‖) ^ 2 := by
  let w := c • b + d • v
  let L := 3.1 * ‖b‖ + 255 * ‖v‖
  have hw : ‖w‖ ≤ Real.sqrt R * L := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg b),
      mul_le_mul_of_nonneg_right hd (norm_nonneg v)]
  have hw' : ‖w‖ ^ 2 ≤ R * L ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hw 2
    rwa [mul_pow, Real.sq_sqrt hr] at h
  have h := (self_xo_inner_charge H w).trans (mul_le_mul hh hw' (sq_nonneg _) (by positivity))
  refine self_xo_young (by positivity) (by positivity) ?_
  have ht := mul_le_mul_of_nonneg_left h (sq_nonneg α)
  unfold w L at ht
  rw [mul_pow α]
  exact ht.trans_eq (by ring)

end HarmonicMap
