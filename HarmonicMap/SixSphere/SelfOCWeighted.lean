module

public import HarmonicMap.Defs.SelfOCNorm
public import HarmonicMap.SixSphere.SelfOCSharp
public import HarmonicMap.SixSphere.SelfOCRow
public import HarmonicMap.SixSphere.SelfOCFrobenius
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Weighted comparison for the six entries

III.5D.2 and III.5G.2 of `main.tex`. Pass the cost by columns to the three output
harmonics. The last coordinate has weight one in odd parity and
weights one half and three halves in even parity.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weighted triangular comparison, including both exceptions of (5D.3). -/
theorem self_oc_weighted (even first : Bool) (p : ℕ) (a b d c e f : ℝ)
    (h₀ : p = 0 → b = 0 ∧ c = 0 ∧ e = 0) (x y : Fin 3 → E) :
    let δ : ℝ := if even then 0.5 else 0
    (a * ⟪x 0, y 0⟫ + b * ⟪x 0, y 1⟫ + d * ⟪x 0, y 2⟫ +
      c * ⟪x 1, y 1⟫ + e * ⟪x 1, y 2⟫ + f * ⟪x 2, y 2⟫) ^ 2 ≤
      selfOCNorm even first p a b d c e f *
        ((selfBlockMass x - δ * ‖x 2‖ ^ 2) * (selfBlockMass y + δ * ‖y 2‖ ^ 2)) := by
  intro δ
  let k : ℝ := if even then 2 / 3 else 1
  have h : ‖a • x 0‖ ^ 2 + ‖b • x 0 + c • x 1‖ ^ 2 +
      k * ‖d • x 0 + e • x 1 + f • x 2‖ ^ 2 ≤
      selfOCNorm even first p a b d c e f * (selfBlockMass x - δ * ‖x 2‖ ^ 2) := by
    dsimp only [selfOCNorm]
    split
    · rename_i he
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at he
      obtain ⟨hb, hc, he'⟩ := h₀ he.2
      simpa [hb, hc, he', k, δ, he.1.2] using self_oc_zero a d f x
    · split
      · exact self_oc_one even a b d c e f x
      · exact self_oc_frobenius even a b d c e f x
  have hn : 0 ≤ δ := by cases even <;> norm_num [δ]
  have hr := self_oc_row even (a • x 0) (b • x 0 + c • x 1)
    (d • x 0 + e • x 1 + f • x 2) y
  simp only [inner_add_left, real_inner_smul_left] at hr
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by unfold selfBlockMass; positivity))
  refine le_trans (le_of_eq ?_) hr
  ring

end HarmonicMap
