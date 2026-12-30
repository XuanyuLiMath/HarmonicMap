module

public import HarmonicMap.Defs.SelfXO
public import HarmonicMap.SixSphere.SelfXOBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The piecewise linear cost of the odd average

III.4D.4 of `main.tex`. Compare each affine segment in (4D.3)
with the rational bound for χ by clearing its positive denominator.
-/

public section

namespace HarmonicMap

/-- The four interpolation values of Q. -/
theorem self_xo_nodes :
    selfXOQ 0 = 0 ∧ selfXOQ 0.08 = 1.87 ∧ selfXOQ 0.125 = 2.15 ∧ selfXOQ 0.40 = 2.60 := by
  norm_num [selfXOQ]

/-- Both estimates in (4D.3), including the breakpoint at 0.08. -/
theorem self_xo_odd {g χ : ℝ} (hg : 0 ≤ g) (hc : χ ≤ 1) (h : χ ≤ g / (g + 0.055)) :
    2.6 * χ ≤ selfXOQ g + 0.27 ∧ (0.08 ≤ g → 2.6 * χ ≤ selfXOQ g) := by
  have hd : 0 < g + 0.055 := by linarith only [hg]
  have ht : 2.6 * χ ≤ 2.6 * g / (g + 0.055) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  by_cases h₁ : g < 0.08
  · simp only [selfXOQ, h₁, ite_true]
    refine ⟨ht.trans ((div_le_iff₀ hd).mpr ?_), fun h' => (not_lt.mpr h' h₁).elim⟩
    linarith only [hg, sq_nonneg (g - 0.023)]
  suffices hh : 2.6 * χ ≤ selfXOQ g from
    ⟨by linarith only [hh], fun _ => hh⟩
  simp only [selfXOQ, h₁, ite_false]
  split
  · apply ht.trans
    apply (div_le_iff₀ hd).mpr
    linarith only [hg, sq_nonneg (g - 0.072)]
  split
  · apply ht.trans
    apply (div_le_iff₀ hd).mpr
    linarith only [hg, sq_nonneg (g - 0.173)]
  · linarith only [hc]

end HarmonicMap
