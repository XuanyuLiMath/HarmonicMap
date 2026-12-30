module

public import HarmonicMap.Defs.SelfMG
public import HarmonicMap.SixSphere.SelfLWDerivatives
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularity of the two even radial modes

III.6B.4 of `main.tex`, (ET2). The third mode is even and its
weighted derivative extends continuously to both poles.
-/

open Set

public section

namespace HarmonicMap

/-- Continuity of the radial profiles and the derivative identity for the third mode. -/
theorem self_mg_mode :
    Continuous selfMGThree ∧ Continuous selfMGT ∧ Continuous selfMGFive ∧
    (∀ t, selfMGThree (-t) = selfMGThree t) ∧
    ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt selfMGThree (selfMGT t / (1 - t ^ 2)) t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold selfMGThree
    fun_prop
  · unfold selfMGT
    fun_prop
  · unfold selfMGFive
    fun_prop
  · intro t
    unfold selfMGThree
    rw [neg_sq]
  · intro t ht
    have hs : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    have hr := self_lw_height (p := fun r => r) (q := fun _ => 1) hasDerivAt_id' t ht
    have hq : HasDerivAt (fun z : ℝ => z ^ 2 - 1 / 9) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const (1 / 9)
    refine ((hr.mul hq).div_const (Real.sqrt (32 / 2079))).congr_deriv ?_
    dsimp only [selfMGT]
    field_simp
    ring

end HarmonicMap
