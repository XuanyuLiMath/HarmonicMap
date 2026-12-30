module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The multipliers for the strong spherical estimates

III.5B.2 and III.5D.2 of `main.tex`. Use 0.60g ≥ σ and t ≥ a. This keeps
the high energy allocation independent of the signed scalar comparison.
-/

public section

namespace HarmonicMap

/-- Parameters for the joint round bound, including the two different degree-two weights. -/
theorem self_hr_parameters (X Y p R L m : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hm : 0 ≤ m) (hm' : m ≤ 0.243) :
    let g := 20 * X ^ 2 + 280 * Y ^ 2
    let σ := 12 * X ^ 2 + 160 * Y ^ 2
    let b := g + (0.05 + 0.19 * p ^ 2)
    let a := b + 0.08 * (R + L)
    let δ := max (40 * m - 6.72) 0
    let t := a / (1 - m)
    0 ≤ g ∧ g ≤ a ∧ 0 ≤ b ∧ b ≤ a ∧ 0 ≤ δ ∧ δ ≤ 12.48 ∧
      0 ≤ t ∧ σ ≤ a ∧ σ ≤ 0.60 * t := by
  intro g σ b a δ t
  have hg : 0 ≤ g := by unfold g; positivity
  have hgb : g ≤ b := le_add_of_nonneg_right (by positivity)
  have hba : b ≤ a := le_add_of_nonneg_right (by positivity)
  have hga := hgb.trans hba
  have ha := hg.trans hga
  have hat : a ≤ t := by
    apply (le_div_iff₀ (show 0 < 1 - m by linarith)).2
    exact mul_le_of_le_one_right ha (by linarith)
  have hs : σ ≤ 0.60 * g := by
    unfold σ g
    linarith only [sq_nonneg Y]
  exact ⟨hg, hga, hg.trans hgb, hba, le_max_right _ _,
    max_le (by linarith) (by linarith), ha.trans hat, by linarith, by linarith⟩

end HarmonicMap
