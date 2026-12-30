module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parameters of the finite inequality

III.6A.1 of `main.tex`. The spread bound in (FI18) keeps the
denominator of the spherical multiplier and the retained quadratic
coefficient positive.
-/

public section

namespace HarmonicMap

/-- The lower and upper bounds for the parameters in (FI18). -/
theorem self_fl_parameters {g R L w : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hw : 0 ≤ w) (hw' : w ≤ 0.059) (p : ℝ) :
    let m := Real.sqrt w
    let δ := 0.05 + 0.19 * p ^ 2
    let δ₁ := 0.08 * (R + L)
    let a := g + δ + δ₁
    let t := a / (1 - m)
    let γ := 12.48 - max (40 * m - 6.72) 0
    let d := 0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.15 * δ₁
    0.01 ≤ d ∧ d ≤ a ∧ 0 < a ∧ 0 < t ∧ 0 < γ ∧ γ ≤ 12.48 := by
  intro m δ δ₁ a t γ d
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm₂ : m ^ 2 = w := Real.sq_sqrt hw
  have hm' : m ≤ 0.243 := (sq_le_sq₀ hm (by norm_num)).mp (by linarith only [hm₂, hw'])
  have hd : 0.01 ≤ d := by
    unfold d δ₁
    linarith only [hg, hr, hl, sq_nonneg p]
  have hda : d ≤ a := by
    unfold d a δ δ₁
    linarith only [hg, hr, hl, sq_nonneg p]
  have ha : 0 < a := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.01) (hd.trans hda)
  refine ⟨hd, hda, ha, div_pos ha (by linarith only [hm']), ?_, sub_le_self _ (le_max_right _ _)⟩
  exact sub_pos.mpr (max_lt_iff.mpr ⟨by linarith only [hm'], by norm_num⟩)

end HarmonicMap
