module

public import P2.LastScalar

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ} {D : SixHarmonics}

@[simp] theorem LastRow.core_D' (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) :
    (R.core x D).D = D := rfl

@[simp] theorem LastRow.core_P' (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) :
    (R.core x D).P = R.params D := rfl

/-- S8 (row I): the degree-two coefficient `Q_2` is large. -/
theorem LastRow.core_Q₂_ge_I (h : rowI.Region D) (hθ : 0.30 ≤ D.θ) :
    0.86 + 14.6 * (0.098 * spread D.x + 0.036 + (0.146 + 0.056 * (D.x 0 - 2)) * D.θ)
      ≤ (rowI.core x D).Q₂ := by
  have hHle := LastRow.core_H_le_I (x := x) h
  have hx0 : D.x 0 ≤ 1.84 := h.le_hi 0
  have hx0lo : 0.16 ≤ D.x 0 := h.lo_le 0
  have hdm : spread D.x ≤ 0.1176 := h.spread_le
  rw [Core.Q₂, Core.Dm]
  simp only [LastRow.core_D', LastRow.core_P', LastRow.params, Comparison.Wj, nuDegree,
    LastRow.core_G, LastRow.core_JStar, LastRow.core_L₀]
  simp only [rowI, Nat.cast_ofNat] at hHle ⊢
  nlinarith [hHle, hx0, hx0lo, hθ, hdm,
    mul_nonneg (show (0:ℝ) ≤ 1.84 - D.x 0 by linarith) (by linarith [hθ] : (0:ℝ) ≤ D.θ),
    mul_nonneg (show (0:ℝ) ≤ D.x 0 - 0.16 by linarith) (by linarith [hθ] : (0:ℝ) ≤ D.θ)]

/-- S8 (row II): the degree-two coefficient `Q_2` is large. -/
theorem LastRow.core_Q₂_ge_II (h : rowII.Region D) (hθ : 0.42 ≤ D.θ) :
    0.86 + 14.6 * (0.098 * spread D.x + 0.036 + (0.146 + 0.056 * (D.x 0 - 2)) * D.θ)
      ≤ (rowII.core x D).Q₂ := by
  have hHle := LastRow.core_H_le_II (x := x) h
  have hx0 : D.x 0 ≤ 1.693 := h.le_hi 0
  have hx0lo : 0.307 ≤ D.x 0 := h.lo_le 0
  have hdm : spread D.x ≤ 0.08 := h.spread_le
  rw [Core.Q₂, Core.Dm]
  simp only [LastRow.core_D', LastRow.core_P', LastRow.params, Comparison.Wj, nuDegree,
    LastRow.core_G, LastRow.core_JStar, LastRow.core_L₀]
  simp only [rowII, Nat.cast_ofNat] at hHle ⊢
  nlinarith [hHle, hx0, hx0lo, hθ, hdm,
    mul_nonneg (show (0:ℝ) ≤ 1.693 - D.x 0 by linarith) (by linarith [hθ] : (0:ℝ) ≤ D.θ),
    mul_nonneg (show (0:ℝ) ≤ D.x 0 - 0.307 by linarith) (by linarith [hθ] : (0:ℝ) ≤ D.θ)]

end HarmonicMap
