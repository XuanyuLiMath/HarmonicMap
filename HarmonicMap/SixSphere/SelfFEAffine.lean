module

public import HarmonicMap.Defs.SelfFE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Interpolation before summing the tail

III.5C.2 of `main.tex`. The sum through degree eighteen is affine with
nonnegative slope. This argument needs no series at the other knots.
-/

public section

namespace HarmonicMap

/-- The rows retained in the finite comparison depend affinely on d. -/
theorem self_fe_affine (f : ℕ → ℝ) :
    ∃ c m : ℝ, 0 ≤ m ∧ ∀ d, selfFERow d f 4 + selfFERow d f 6 +
      ∑ i ∈ Finset.range 6, selfFERow d f (2 * i + 8) = c + d * m := by
  let w := fun j : ℕ => (j : ℝ) * (j + 5) * f j ^ 2
  have hw (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  have h (d : ℝ) (j : ℕ) : selfFERow d f j = selfFERow 0 f j + d * w j := by
    unfold w selfFERow
    ring
  refine ⟨selfFERow 0 f 4 + selfFERow 0 f 6 +
      ∑ i ∈ Finset.range 6, selfFERow 0 f (2 * i + 8),
    w 4 + w 6 + ∑ i ∈ Finset.range 6, w (2 * i + 8),
    add_nonneg (add_nonneg (hw _) (hw _)) (Finset.sum_nonneg fun i _ => hw _), ?_⟩
  intro d
  have hs : (∑ i ∈ Finset.range 6, selfFERow d f (2 * i + 8)) =
      (∑ i ∈ Finset.range 6, selfFERow 0 f (2 * i + 8)) +
        d * ∑ i ∈ Finset.range 6, w (2 * i + 8) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => h d _)
  rw [hs, h d 4, h d 6]
  ring

end HarmonicMap
