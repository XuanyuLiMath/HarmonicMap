module

public import P2.DefsStressCore

@[expose] public section

namespace HarmonicMap

example {G v : ℝ} (hGlo : 0.36 + 0.28 * (0.958632 - 2607 / 280 * (0.08 * 0.16)) ≤ G)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    16.3 * (0.28 : ℝ) ≤ G / 0.082 - (65.1 * 0.28) ^ 2 * v / (32 * (36 * 0.28)) - 0.28 * 1.25 := by
  rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0)
      (by norm_num : (32 * (36 * 0.28) : ℝ) ≠ 0), le_sub_iff_add_le,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 0.082 * (32 * (36 * 0.28)))]
  nlinarith [hGlo, hv0, hv1]

end HarmonicMap
