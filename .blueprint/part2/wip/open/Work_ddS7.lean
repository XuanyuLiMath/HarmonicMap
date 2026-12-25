module

public import P2.LastScalar

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ} {R : LastRow} {D : SixHarmonics}

/-- The bounds for `r_φ`, abstractly. -/
theorem rphi_bounds_aux {G Lc W μ y : ℝ} (hG : 0 ≤ G) (hLc : 0 ≤ Lc)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμy : 1 ≤ y * μ) (hy1 : y ≤ 1.013)
    (h28GLc : 28 * G ≤ Lc) (hW0 : 0 < 2 * W)
    (hlo : 0.90 * (2 * W) ≤ 28 * G + Lc) (hhi : 28 * G + Lc * 1.013 ≤ 2 * W) :
    0.90 ≤ (28 * G * μ + Lc * y) / (2 * W) ∧ (28 * G * μ + Lc * y) / (2 * W) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hW0]
    have hLcy : Lc / μ ≤ Lc * y := by rw [div_le_iff₀ hμ0]; nlinarith [hμy]
    have hid : 28 * G * μ + Lc / μ - (28 * G + Lc) = (1 - μ) * (Lc / μ - 28 * G) := by
      field_simp; ring
    have hp : 0 ≤ (1 - μ) * (Lc / μ - 28 * G) := by
      apply mul_nonneg (by linarith)
      rw [sub_nonneg, le_div_iff₀ hμ0]; nlinarith [h28GLc, hμ1]
    linarith [hLcy, hid, hp, hlo]
  · rw [div_le_iff₀ hW0]
    nlinarith [hhi, mul_nonneg hG (by linarith [hμ1] : (0:ℝ) ≤ 1 - μ),
      mul_nonneg hLc (by linarith [hy1] : (0:ℝ) ≤ 1.013 - y)]

/-- S7: the `r_φ` of a row lies in `[0.90, 1]`. -/
theorem LastRow.core_rphi (hR : R = rowI ∨ R = rowII) {μ y : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμy : 1 ≤ y * μ) (hy1 : y ≤ 1.013) :
    0.90 ≤ (28 * (R.core x D).G * μ + (R.core x D).Lc * y) / (2 * (R.core x D).W)
      ∧ (28 * (R.core x D).G * μ + (R.core x D).Lc * y) / (2 * (R.core x D).W) ≤ 1 := by
  rcases hR with rfl | rfl
  · rw [rowI.core_W, rowI.core_Lc, rowI.core_G]
    simp only [rowI]
    exact rphi_bounds_aux (by norm_num) (by norm_num) hμ0 hμ1 hμy hy1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [rowII.core_W, rowII.core_Lc, rowII.core_G]
    simp only [rowII]
    exact rphi_bounds_aux (by norm_num) (by norm_num) hμ0 hμ1 hμy hy1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end HarmonicMap
