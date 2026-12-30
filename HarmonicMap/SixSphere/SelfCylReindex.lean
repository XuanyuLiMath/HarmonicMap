module

import HarmonicMap.SixSphere.SelfG12Parity
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import HarmonicMap.SixSphere.SelfEvenCollect

/-!
# Reindexing the two round parity series

III.4E.2–3, (RE11) of `main.tex`. Separate the two initial contributing
degrees of each parity before applying the estimates for its tail.
-/

public section

namespace HarmonicMap

private theorem cyl_reindex_sum {C : ℕ → ℝ} (hc : Summable C) (k : ℕ) :
    Summable (fun j : ℕ => C (2 * j + k)) :=
  hc.comp_injective (i := fun j => 2 * j + k) (fun _ _ h => by simpa using h)

private theorem cyl_reindex_parity {C : ℕ → ℝ} (hc : Summable C) :
    (∑' j, C j) = (∑' j : ℕ, C (2 * j)) + ∑' j : ℕ, C (2 * j + 1) :=
  (tsum_even_add_odd (f := C) (cyl_reindex_sum hc 0) (cyl_reindex_sum hc 1)).symm

/-- The even tail starts at degree four after retaining the constant and quadratic. -/
theorem self_cyl_reindex_even {C B : ℕ → ℝ} (hc : Summable C) (hb : Summable B)
    (hz : ∀ j, C (2 * j + 1) = 0) (hle : ∀ j, C (2 * j + 4) ≤ B j) :
    ∑' j, C j ≤ C 0 + C 2 + ∑' j, B j := by
  rw [cyl_reindex_parity hc]
  simp only [hz, tsum_zero, add_zero]
  have he : (∑' j : ℕ, C (2 * j)) = C 0 + C 2 + ∑' j : ℕ, C (2 * j + 4) :=
    self_even_two_terms hc 0
  rw [he]
  exact add_le_add_right ((cyl_reindex_sum hc 4).tsum_le_tsum hle hb) _

/-- With zero linear term the odd tail starts at seven after retaining degrees three and five. -/
theorem self_cyl_reindex_odd {C B : ℕ → ℝ} (hc : Summable C) (hb : Summable B)
    (hz : ∀ j, C (2 * j) = 0) (h₁ : C 1 = 0) (hle : ∀ j, C (2 * j + 7) ≤ B j) :
    ∑' j, C j ≤ C 3 + C 5 + ∑' j, B j := by
  rw [cyl_reindex_parity hc]
  simp only [hz, tsum_zero, zero_add]
  rw [self_g_twelve_odd_step hc 1, h₁, zero_add, self_even_two_terms hc 3]
  exact add_le_add_right ((cyl_reindex_sum hc 7).tsum_le_tsum hle hb) _

end HarmonicMap
