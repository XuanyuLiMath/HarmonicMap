module

public import HarmonicMap.Defs.SelfFE
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# The polygonal lower bound in (FE2)

III.5C.1 and III.8.6 of `main.tex`. The lower envelope is increasing
and concave, so each chord used on a rectangle gives a lower bound.
-/

public section

namespace HarmonicMap

/-- The interpolation is nondecreasing, including on its final horizontal segment. -/
theorem self_fe_monotone : Monotone selfFEValue := by
  intro x y h
  unfold selfFEValue
  gcongr

private theorem fe_concave_min {f g : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hg : ConcaveOn ℝ Set.univ g) : ConcaveOn ℝ Set.univ (fun x => min (f x) (g x)) :=
  hf.inf hg

private theorem fe_concave_line {a b c : ℝ} (ha : 0 ≤ a) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => a * (x + b) + c) := by
  have h : ConcaveOn ℝ Set.univ (id : ℝ → ℝ) := concaveOn_id convex_univ
  exact ((h.add_const b).smul ha).add_const c

/-- The lower envelope is concave on the full real line. -/
theorem self_fe_concave : ConcaveOn ℝ Set.univ selfFEValue := by
  unfold selfFEValue
  simp only [sub_eq_add_neg]
  repeat' refine fe_concave_min (fe_concave_line (by norm_num)) ?_
  exact concaveOn_const _ convex_univ

/-- Values of the lower envelope at the nine knots in the order of the table in (FE2). -/
theorem self_fe_knots :
    selfFEValue 0.01 = -1.54 ∧ selfFEValue 0.02 = -0.89 ∧
    selfFEValue 0.04 = -0.37 ∧ selfFEValue 0.075 = 0.20 ∧
    selfFEValue 0.125 = 0.54 ∧ selfFEValue 0.20 = 0.79 ∧
    selfFEValue 0.35 = 1.03 ∧ selfFEValue 0.60 = 1.21 ∧ selfFEValue 1 = 1.35 := by
  norm_num [selfFEValue, min_def]

end HarmonicMap
