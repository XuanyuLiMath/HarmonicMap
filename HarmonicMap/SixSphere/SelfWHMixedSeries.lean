module

public import HarmonicMap.SixSphere.SelfWHMixedTail
import Mathlib.Tactic.Ring

/-!
# The higher angular part of the mixed series

III.4E.2 of `main.tex`, (AW3). The mixed series of (4C.4)
starts at index zero. Preserve the first two terms and charge
the next two separately before using the uniform tail price.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

private theorem wh_mixed_split {f : ℕ → ℝ} (hf : Summable f) {a b c : ℝ}
    (ha : |f 2| ≤ a) (hb : |f 3| ≤ b) (hc : |∑' i, f (i + 4)| ≤ c) :
    |(∑' i, f i) - f 0 - f 1| ≤ a + b + c := by
  have h : (∑' i, f i) - f 0 - f 1 = f 2 + f 3 + ∑' i, f (i + 4) := by
    rw [← hf.sum_add_tsum_nat_add 4, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_one]
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

/-- The complete height-wise cost for (4C.4) after the first two weak modes. -/
theorem self_wh_mixed_series (b Y α z : ℝ) (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) (g : Fin 6 → 𝕋 → ℝ) (hg : ∀ k, Continuous (g k))
    {y : 𝔽 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    let r := Real.sqrt (1 - z ^ 2)
    let C := fun i => selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let B := fun n k => harmonicProj 5 n (g k)
    let Q := fun n j => ∑ k, degreeStep 5 (n + 1) k (B j k)
    let A := fun n => (selfModeU n)⁻¹ • Q n n
    let L := fun n => (selfModeV (n + 2))⁻¹ • Q n (n + 2)
    let V := fun n => harmonicProj 5 (n + 1) (fun η : 𝕋 => y η)
    let T := fun n : ℕ => C (-(n : ℝ)) * ⟪Q n n, V n⟫ +
      C ((n : ℝ) + 6) * ⟪Q n (n + 2), V n⟫
    let F := fun n : ℕ => 9 * ‖A n‖ ^ 2 + 9 * ‖L n‖ ^ 2 +
      1.5 * ((n : ℝ) + 1) * (n + 5) * ‖V n‖ ^ 2
    |2 * r * (∑' n, T n) - 2 * r * T 0 - 2 * r * T 1| ≤
      (4.42 * r * ‖A 2‖ ^ 2 + 12.1 * ‖L 2‖ ^ 2 + 42 * ‖V 2‖ ^ 2) +
      (5.6 * ‖A 3‖ ^ 2 + 11.6 * ‖L 3‖ ^ 2 + 46 * ‖V 3‖ ^ 2) + (∑' i, F (i + 4)) := by
  intro r C B Q A L V T F
  obtain ⟨ht, -, he⟩ := self_wh_mixed_tail b Y α z hR hl hz g hg hy
  rw [← tsum_mul_left]
  exact wh_mixed_split (f := fun n => 2 * r * T n) ht
    (self_wh_shift b Y α z hR hl hz 2 (by decide) B (V 2))
    (self_wh_shift b Y α z hR hl hz 3 (by decide) B (V 3)) he

end HarmonicMap
