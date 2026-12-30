module

public import HarmonicMap.Defs.SelfWJ
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two dual estimates for the adjacent multiplier

III.4E.1, (WJ) of `main.tex` lines 15164–15171. Apply weighted
Cauchy first in the coordinates b and v, then in b and m after
expanding the shifted mean.
-/

public section

namespace HarmonicMap

/-- The adjacent multiplier satisfies both strong moment bounds in (WJ). -/
theorem self_wj_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m b : E) (r : ℝ) :
    let v := m + (0.2 : ℝ) • b
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    ‖J‖ ^ 2 ≤ min (selfWJA r * σ) (selfWJB r * P) := by
  intro v J σ P
  have bound (p q : E) (x y : ℝ) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
      ‖x • p + y • q‖ ^ 2 ≤
        (x ^ 2 / A + y ^ 2 / B) * (A * ‖p‖ ^ 2 + B * ‖q‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs x, ← sq_abs y]
    field_simp
    linarith only [sq_nonneg (A * |y| * ‖p‖ - B * |x| * ‖q‖)]
  apply le_min
  · exact bound b v (selfWJCoeffB r) (selfWJCoeffV r)
      (by norm_num : (0 : ℝ) < 12) (by norm_num : (0 : ℝ) < 160)
  · have he : J = (selfWJCoeffB r + 0.2 * selfWJCoeffV r) • b + selfWJCoeffV r • m := by
      unfold J v
      module
    rw [he]
    refine (bound b m _ _ (by norm_num : (0 : ℝ) < 0.15)
      (by norm_num : (0 : ℝ) < 6.5)).trans_eq ?_
    unfold selfWJB P
    ring

end HarmonicMap
