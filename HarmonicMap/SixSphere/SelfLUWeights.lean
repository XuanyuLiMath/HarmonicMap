module

public import HarmonicMap.SixSphere.SelfLQTable
import Mathlib.Tactic.NormNum

/-!
# The common weights for the skew source

III.6B.3 of `main.tex`, (EV7). The complementary floor is the smaller
of the two floors in (FI2), and the larger constant-mode correction
can be used for both columns.
-/

public section

namespace HarmonicMap

/-- Positivity and ordering of the inverse weights on the three angular columns. -/
theorem self_lu_weights {p g m : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hg : 0 ≤ g)
    (hg' : g < 5 / 3) (hm : m < 0.243) :
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    0 < selfLQZ p g δ c ∧ selfLQZ p g δ c ≤ selfLQY p g δ c ∧
      0 ≤ selfLQMuY p g δ c ∧ 0 ≤ selfLQMuZ p g δ c ∧
      selfLQMuY p g δ c ≤ selfLQMuN p g δ c ∧ selfLQMuZ p g δ c ≤ selfLQMuN p g δ c := by
  intro δ c
  obtain ⟨hy, hz, -⟩ := self_lq_table hp hp' hg hg' hm
  have hY : 0 < selfLQY p g δ c := lt_of_lt_of_le hy.1 hy.2.1
  have hZ : 0 < selfLQZ p g δ c := lt_of_lt_of_le hz.1 hz.2.1
  exact ⟨hZ, sub_le_self _ (by norm_num : (0 : ℝ) ≤ 14),
    sub_nonneg.mpr ((inv_le_inv₀ hY hy.1).mpr hy.2.1),
    sub_nonneg.mpr ((inv_le_inv₀ hZ hz.1).mpr hz.2.1),
    le_max_left _ _, le_max_right _ _⟩

end HarmonicMap
