module

public import HarmonicMap.SixSphere.LastScalar

/-!
# The even degrees of the two last tests, in real numbers

`main.tex` lines 3988–4014: lower bounds for the coefficient of degree two and for the terms of
degree four, six and at least eight.
-/

@[expose] public section

namespace HarmonicMap

variable {τ : ℝ} {x : Fin 7 → ℝ}

/-! ### The coefficient of degree two -/

section DegreeTwo

variable {x : Fin 7 → ℝ} {D : SixHarmonics}

/-- Row I: the degree-two coefficient `Q_2` is large. -/
theorem LastRow.core_Q₂_ge_I (h : rowI.Region D) (hθ : 0.30 ≤ D.θ) :
    0.86 + 14.6 * (0.098 * spread D.x + 0.036 + (0.146 + 0.056 * (D.x 0 - 2)) * D.θ)
      ≤ (rowI.core x D).Q₂ := by
  have hHle := LastRow.core_H_le_I (x := x) h
  have hx0 : D.x 0 ≤ 1.84 := h.le_hi 0
  have hx0lo : 0.16 ≤ D.x 0 := h.lo_le 0
  have hdm : spread D.x ≤ 0.1176 := h.spread_le
  rw [Core.Q₂, Core.Dm]
  simp only [LastRow.core_D, LastRow.core_P, LastRow.params, Comparison.Wj, nuDegree,
    LastRow.core_G, LastRow.core_JStar, LastRow.core_L₀]
  simp only [rowI, Nat.cast_ofNat] at hHle ⊢
  nlinarith [hHle, hx0, hx0lo, hθ, hdm,
    mul_nonneg (show (0:ℝ) ≤ 1.84 - D.x 0 by linarith) (by linarith [hθ] : (0:ℝ) ≤ D.θ),
    mul_nonneg (show (0:ℝ) ≤ D.x 0 - 0.16 by linarith) (by linarith [hθ] : (0:ℝ) ≤ D.θ)]

/-- Row II: the degree-two coefficient `Q_2` is large. -/
theorem LastRow.core_Q₂_ge_II (h : rowII.Region D) (hθ : 0.42 ≤ D.θ) :
    0.86 + 14.6 * (0.098 * spread D.x + 0.036 + (0.146 + 0.056 * (D.x 0 - 2)) * D.θ)
      ≤ (rowII.core x D).Q₂ := by
  have hHle := LastRow.core_H_le_II (x := x) h
  have hx0 : D.x 0 ≤ 1.693 := h.le_hi 0
  have hx0lo : 0.307 ≤ D.x 0 := h.lo_le 0
  have hdm : spread D.x ≤ 0.08 := h.spread_le
  rw [Core.Q₂, Core.Dm]
  simp only [LastRow.core_D, LastRow.core_P, LastRow.params, Comparison.Wj, nuDegree,
    LastRow.core_G, LastRow.core_JStar, LastRow.core_L₀]
  simp only [rowII, Nat.cast_ofNat] at hHle ⊢
  nlinarith [hHle, hx0, hx0lo, hθ, hdm,
    mul_nonneg (show (0:ℝ) ≤ 1.693 - D.x 0 by linarith) (by linarith [hθ] : (0:ℝ) ≤ D.θ),
    mul_nonneg (show (0:ℝ) ≤ D.x 0 - 0.307 by linarith) (by linarith [hθ] : (0:ℝ) ≤ D.θ)]

end DegreeTwo

/-! ### The degree lemmas for the tail -/

section Tail

variable {x : Fin 7 → ℝ} {R : LastRow} {D : SixHarmonics}

/-- The generic step bounding one degree of the tail (`main.tex` II.D, degrees `j ≥ 4`). -/
theorem degree_step {q M r c X L b n a : ℝ} (hq : 0 ≤ q) (hM : M ≤ r * q)
    (hc : c ≤ 17 / 8 * X * q) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hn : n ≤ a - r * b - 85 / 8 * X * L) : n * q ≤ a * q - b * M - 5 * L * c := by
  nlinarith [mul_le_mul_of_nonneg_right hn hq, mul_le_mul_of_nonneg_left hM hb,
    mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 5 * L)]

/-- The tail at degree four. -/
theorem LastRow.core_tail4 (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) (cost : ℕ → ℝ) :
    (R.core x D).tail cost 4
      = (12 * (R.core x D).H + 9 + 8 * (R.core x D).G + (R.core x D).JStar
            + 38.75 * (R.core x D).L₀) * D.q 4
        - (14.94 + 8 * (R.core x D).G + (R.core x D).JStar + 36.5625 * (R.core x D).L₀) * D.M 4
        - 5 * (R.core x D).L₀ * cost 4 := by
  rw [Core.tail]
  simp only [LastRow.core_D, sphericalEigenvalue, nuDegree, Comparison.Wj]
  push_cast
  ring

/-- Degree four: the contribution of degree four to the tail is at least `(9.6 + ch) q_4`. -/
theorem LastRow.core_tail4_ge (hR : R = rowI ∨ R = rowII) (h : R.Region D) {cost : ℕ → ℝ}
    (hvar : lengthVariance D.x 1 ≤ 0.0126 * spread D.x) (hM : D.M 4 ≤ 8 / 15 * D.q 4)
    (hcost : cost 4 ≤ 17 / 8 * D.x 0 * D.q 4) :
    (9.6 + (0.86 + 21 * (R.core x D).G * lengthVariance D.x 1)) * D.q 4
      ≤ (R.core x D).tail cost 4 := by
  rw [R.core_tail4]
  have hHge := R.core_H_ge (x := x) hR h
  have hd : 0 ≤ spread D.x := by rw [spread]; positivity
  refine degree_step (h.q_nonneg 4) hM hcost ?_ ?_ ?_
  · rw [R.core_L₀]; rcases hR with rfl | rfl <;> · simp only [rowI, rowII]; positivity
  · rw [R.core_G, R.core_JStar, R.core_L₀]; rcases hR with rfl | rfl <;>
      · simp only [rowI, rowII]; nlinarith [h.le_hi 0, h.lo_le 0]
  · rw [R.core_G, R.core_JStar, R.core_L₀]
    rcases hR with rfl | rfl
    · have hx0 : D.x 0 ≤ 1.84 := h.le_hi 0
      have hdm : spread D.x ≤ 0.1176 := h.spread_le
      simp only [rowI] at hHge ⊢
      nlinarith [hHge, hvar, hx0, hdm, hd,
        mul_nonneg (by norm_num : (0:ℝ) ≤ 21 * (0.36 + 0.425 * (0.756 - 7 * 0.030)))
          (sub_nonneg.mpr hvar)]
    · have hx0 : D.x 0 ≤ 1.693 := h.le_hi 0
      have hdm : spread D.x ≤ 0.08 := h.spread_le
      simp only [rowII] at hHge ⊢
      nlinarith [hHge, hvar, hx0, hdm, hd,
        mul_nonneg (by norm_num : (0:ℝ) ≤ 21 * (0.36 + 0.48 * (0.756 - 7 * 0.0475)))
          (sub_nonneg.mpr hvar)]

/-- The tail at degree six. -/
theorem LastRow.core_tail6 (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) (cost : ℕ → ℝ) :
    (R.core x D).tail cost 6
      = (42 * (R.core x D).H + 18 + 8 * (R.core x D).G + (R.core x D).JStar
            + (36.25 + 100 / 70) * (R.core x D).L₀) * D.q 6
        - (23.04 + 8 * (R.core x D).G + (R.core x D).JStar
            + (36.25 + 12.5 / 70) * (R.core x D).L₀) * D.M 6
        - 5 * (R.core x D).L₀ * cost 6 := by
  rw [Core.tail]
  simp only [LastRow.core_D, sphericalEigenvalue, nuDegree, Comparison.Wj]
  push_cast
  ring

/-- Degree six: the contribution of degree six to the tail is at least `(25.904 + ch) q_6`. -/
theorem LastRow.core_tail6_ge (hR : R = rowI ∨ R = rowII) (h : R.Region D) {cost : ℕ → ℝ}
    (hvar : lengthVariance D.x 1 ≤ 0.0126 * spread D.x) (hM : D.M 6 ≤ 12 / 19 * D.q 6)
    (hcost : cost 6 ≤ 17 / 8 * D.x 0 * D.q 6) :
    (25.904 + (0.86 + 21 * (R.core x D).G * lengthVariance D.x 1)) * D.q 6
      ≤ (R.core x D).tail cost 6 := by
  rw [R.core_tail6]
  have hHge := R.core_H_ge (x := x) hR h
  have hd : 0 ≤ spread D.x := by rw [spread]; positivity
  refine degree_step (h.q_nonneg 6) hM hcost ?_ ?_ ?_
  · rw [R.core_L₀]; rcases hR with rfl | rfl <;> · simp only [rowI, rowII]; positivity
  · rw [R.core_G, R.core_JStar, R.core_L₀]; rcases hR with rfl | rfl <;>
      · simp only [rowI, rowII]; nlinarith [h.le_hi 0, h.lo_le 0]
  · rw [R.core_G, R.core_JStar, R.core_L₀]
    rcases hR with rfl | rfl
    · have hx0 : D.x 0 ≤ 1.84 := h.le_hi 0
      have hdm : spread D.x ≤ 0.1176 := h.spread_le
      simp only [rowI] at hHge ⊢
      nlinarith [hHge, hvar, hx0, hdm, hd,
        mul_nonneg (by norm_num : (0:ℝ) ≤ 21 * (0.36 + 0.425 * (0.756 - 7 * 0.030)))
          (sub_nonneg.mpr hvar)]
    · have hx0 : D.x 0 ≤ 1.693 := h.le_hi 0
      have hdm : spread D.x ≤ 0.08 := h.spread_le
      simp only [rowII] at hHge ⊢
      nlinarith [hHge, hvar, hx0, hdm, hd,
        mul_nonneg (by norm_num : (0:ℝ) ≤ 21 * (0.36 + 0.48 * (0.756 - 7 * 0.0475)))
          (sub_nonneg.mpr hvar)]

/-- Degree `j ≥ 8`: the tail contribution of a high degree is at least `(.088 λ_j + ch) q_j`. -/
theorem LastRow.core_tail_ge8 (hR : R = rowI ∨ R = rowII) (h : R.Region D) {j : ℕ} (hj : 8 ≤ j)
    {cost : ℕ → ℝ} (hvar : lengthVariance D.x 1 ≤ 0.0126 * spread D.x)
    (hM : D.M j ≤ 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * D.q j)
    (hcost : cost j ≤ 17 / 8 * D.x 0 * D.q j) :
    (0.088 * sphericalEigenvalue 6 j + (0.86 + 21 * (R.core x D).G * lengthVariance D.x 1)) * D.q j
      ≤ (R.core x D).tail cost j := by
  rw [Core.tail]
  simp only [LastRow.core_D]
  have hL₀nn : 0 ≤ (R.core x D).L₀ := by
    rw [R.core_L₀]; rcases hR with rfl | rfl <;> · simp only [rowI, rowII]; positivity
  have hG0 : 0 ≤ (R.core x D).G := by
    rw [R.core_G]; rcases hR with rfl | rfl <;> · simp only [rowI, rowII]; norm_num
  have hJ0 : 0 ≤ (R.core x D).JStar := by
    rw [R.core_JStar]; rcases hR with rfl | rfl <;> · simp only [rowI, rowII]; norm_num
  refine degree_step (h.q_nonneg j) hM hcost hL₀nn ?_ ?_
  · -- `0 ≤` the degree-`j` coefficient of `M_j`
    have hν : (0:ℝ) < nuDegree j := by rw [nuDegree]; positivity
    have hlam0 : (0:ℝ) ≤ sphericalEigenvalue 6 j := by
      rw [sphericalEigenvalue]; have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; push_cast; nlinarith
    have hWj : 0 ≤ Comparison.Wj j := by rw [Comparison.Wj]; positivity
    nlinarith [hlam0, hG0, hJ0, hL₀nn, hWj, mul_nonneg hL₀nn hWj]
  · -- the numeric inequality
    have hν : (0:ℝ) < nuDegree j := by rw [nuDegree]; positivity
    have hr1 : 2 * (j : ℝ) / (2 * (j : ℝ) + 7) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
    have hlam : (104:ℝ) ≤ sphericalEigenvalue 6 j := by
      have hjc : (8:ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      rw [sphericalEigenvalue]; push_cast
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (j : ℝ) - 8)
        (by linarith : (0:ℝ) ≤ (j : ℝ) + 13)]
    have hWj : 0 ≤ Comparison.Wj j := by rw [Comparison.Wj]; positivity
    have hb0 : 0 ≤ 0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
        + 8 * (R.core x D).G + (R.core x D).JStar + (R.core x D).L₀ * Comparison.Wj j := by
      nlinarith [hlam, hG0, hJ0, hL₀nn, hWj, mul_nonneg hL₀nn hWj]
    have hrb : 2 * (j : ℝ) / (2 * (j : ℝ) + 7)
        * (0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
          + 8 * (R.core x D).G + (R.core x D).JStar + (R.core x D).L₀ * Comparison.Wj j)
        ≤ 0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
          + 8 * (R.core x D).G + (R.core x D).JStar + (R.core x D).L₀ * Comparison.Wj j :=
      mul_le_of_le_one_left hb0 hr1
    have hab : ((R.core x D).H * (sphericalEigenvalue 6 j - 24)
          + 0.3 * (sphericalEigenvalue 6 j - 6) + 8 * (R.core x D).G + (R.core x D).JStar
          + (R.core x D).L₀ * (36.25 + 100 / nuDegree j))
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
          + 8 * (R.core x D).G + (R.core x D).JStar + (R.core x D).L₀ * Comparison.Wj j)
        = (R.core x D).H * (sphericalEigenvalue 6 j - 24) + 0.03 * sphericalEigenvalue 6 j - 7.02
          + (R.core x D).L₀ * (100 / nuDegree j - 12.5 / nuDegree j) := by
      rw [Comparison.Wj]; ring
    have hLν : 0 ≤ (R.core x D).L₀ * (100 / nuDegree j - 12.5 / nuDegree j) :=
      mul_nonneg hL₀nn (by rw [div_sub_div_same]; exact div_nonneg (by norm_num) hν.le)
    have hfin : 0.088 * sphericalEigenvalue 6 j
          + (0.86 + 21 * (R.core x D).G * lengthVariance D.x 1)
        ≤ (R.core x D).H * (sphericalEigenvalue 6 j - 24) + 0.03 * sphericalEigenvalue 6 j - 7.02
          - 85 / 8 * D.x 0 * (R.core x D).L₀ := by
      have hGv := R.core_G (x := x) (D := D)
      have hLv := R.core_L₀ (x := x) (D := D)
      have hHge := R.core_H_ge (x := x) hR h
      set Hv := (R.core x D).H with hHvdef
      rcases hR with rfl | rfl
      · rw [hGv, hLv]
        have hx0 : D.x 0 ≤ 1.84 := h.le_hi 0
        have hdm : spread D.x ≤ 0.1176 := h.spread_le
        simp only [rowI] at hHge ⊢
        nlinarith [hHge, hlam, hvar, hx0, hdm,
          mul_nonneg (by norm_num : (0:ℝ) ≤ 21 * (0.36 + 0.425 * (0.756 - 7 * 0.030)))
            (sub_nonneg.mpr hvar),
          mul_nonneg (by linarith [hHge] : (0:ℝ) ≤ Hv - 0.57375)
            (by linarith [hlam] : (0:ℝ) ≤ sphericalEigenvalue 6 j - 104)]
      · rw [hGv, hLv]
        have hx0 : D.x 0 ≤ 1.693 := h.le_hi 0
        have hdm : spread D.x ≤ 0.08 := h.spread_le
        simp only [rowII] at hHge ⊢
        nlinarith [hHge, hlam, hvar, hx0, hdm,
          mul_nonneg (by norm_num : (0:ℝ) ≤ 21 * (0.36 + 0.48 * (0.756 - 7 * 0.0475)))
            (sub_nonneg.mpr hvar),
          mul_nonneg (by linarith [hHge] : (0:ℝ) ≤ Hv - 0.648)
            (by linarith [hlam] : (0:ℝ) ≤ sphericalEigenvalue 6 j - 104)]
    linarith [hrb, hab, hLν, hfin]

end Tail

end HarmonicMap
