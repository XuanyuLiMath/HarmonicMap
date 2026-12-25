module

public import P2.LastScalar

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ} {R : LastRow} {D : SixHarmonics}

/-- S6: the variance cost is covered by `σ` and `V_c`. -/
theorem LastRow.core_variance (hR : R = rowI ∨ R = rowII) (h : R.Region D) :
    ((R.core x D).W * √(0.0136 * spread D.x)
        + 2 * R.β * 1.55 * 31.25 * √(correctionMass R.τ D.x / (7 * D.s))) ^ 2 ≤ 4 * 6 * R.Vc := by
  have hs7 : (0:ℝ) < 7 * D.s := by linarith [h.s_ge]
  rcases hR with rfl | rfl
  · -- row I
    have hW : (rowI.core x D).W = 22.9053 := by rw [rowI.core_W, rowI.core_G]; norm_num [rowI]
    have hdm : spread D.x ≤ 0.1176 := h.spread_le
    have hcorr : correctionMass 0.030 D.x ≤ 0.00407 := h.corr_le
    have hs1 : √(0.0136 * spread D.x) ≤ 0.04 :=
      (Real.sqrt_le_sqrt (by nlinarith [hdm])).trans_eq (Real.sqrt_sq (by norm_num))
    have hs2 : √(correctionMass 0.030 D.x / (7 * D.s)) ≤ 0.0244 := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by norm_num))
      rw [div_le_iff₀ hs7]; nlinarith [hcorr, h.s_ge]
    rw [hW]
    have hsum : 22.9053 * √(0.0136 * spread D.x)
        + 2 * 0.425 * 1.55 * 31.25 * √(correctionMass 0.030 D.x / (7 * D.s))
        ≤ 22.9053 * 0.04 + 2 * 0.425 * 1.55 * 31.25 * 0.0244 :=
      add_le_add (mul_le_mul_of_nonneg_left hs1 (by norm_num))
        (mul_le_mul_of_nonneg_left hs2 (by norm_num))
    have hnn : 0 ≤ 22.9053 * √(0.0136 * spread D.x)
        + 2 * 0.425 * 1.55 * 31.25 * √(correctionMass 0.030 D.x / (7 * D.s)) := by positivity
    calc _ ≤ (22.9053 * 0.04 + 2 * 0.425 * 1.55 * 31.25 * 0.0244) ^ 2 :=
          pow_le_pow_left₀ hnn hsum 2
      _ ≤ 4 * 6 * rowI.Vc := by norm_num [rowI]
  · -- row II
    have hW : (rowII.core x D).W = 23.48448 := by rw [rowII.core_W, rowII.core_G]; norm_num [rowII]
    have hdm : spread D.x ≤ 0.08 := h.spread_le
    have hcorr : correctionMass 0.0475 D.x ≤ 0.0037 := h.corr_le
    have hs1 : √(0.0136 * spread D.x) ≤ 0.033 :=
      (Real.sqrt_le_sqrt (by nlinarith [hdm])).trans_eq (Real.sqrt_sq (by norm_num))
    have hs2 : √(correctionMass 0.0475 D.x / (7 * D.s)) ≤ 0.02327 := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by norm_num))
      rw [div_le_iff₀ hs7]; nlinarith [hcorr, h.s_ge]
    rw [hW]
    have hsum : 23.48448 * √(0.0136 * spread D.x)
        + 2 * 0.48 * 1.55 * 31.25 * √(correctionMass 0.0475 D.x / (7 * D.s))
        ≤ 23.48448 * 0.033 + 2 * 0.48 * 1.55 * 31.25 * 0.02327 :=
      add_le_add (mul_le_mul_of_nonneg_left hs1 (by norm_num))
        (mul_le_mul_of_nonneg_left hs2 (by norm_num))
    have hnn : 0 ≤ 23.48448 * √(0.0136 * spread D.x)
        + 2 * 0.48 * 1.55 * 31.25 * √(correctionMass 0.0475 D.x / (7 * D.s)) := by positivity
    calc _ ≤ (23.48448 * 0.033 + 2 * 0.48 * 1.55 * 31.25 * 0.02327) ^ 2 :=
          pow_le_pow_left₀ hnn hsum 2
      _ ≤ 4 * 6 * rowII.Vc := by norm_num [rowII]

end HarmonicMap
