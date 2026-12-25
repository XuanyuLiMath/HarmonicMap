module

public import P2.ReductionRows

@[expose] public section

namespace HarmonicMap

open scoped Topology

variable {D : SixHarmonics}

/-- Lower bound for `H` in row one (`β = 3/10`). -/
theorem rowOne_H_lb {β σ C : ℝ} (hβ : β = 3/10) (hz0 : 0 ≤ D.z) (hw0 : 0 ≤ D.w) :
    (3/10) * (361/16 + 849/800 * spread D.x) / 18 + spread D.x / 50
      ≤ (reductionTest β σ C D).H := by
  rw [reductionTest_H, hβ]
  nlinarith [hz0, hw0]

section RowOne

variable (C : ℝ)

theorem rowOne_Vc_nonneg (hd0 : 0 ≤ spread D.x) : 0 ≤ (reductionTest (3/10) 3 C D).Vc := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hVc⟩ := reductionTest_constants (3/10) 3 C D (by norm_num)
  rw [hVc]; positivity

theorem rowOne_Vc_le (hd0 : 0 ≤ spread D.x) :
    (reductionTest (3/10) 3 C D).Vc ≤ 0.6602 * spread D.x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hVc⟩ := reductionTest_constants (3/10) 3 C D (by norm_num)
  rw [hVc]; nlinarith [hd0]

theorem rowOne_a2 : (reductionTest (3/10) 3 C D).A 2 ^ 2 ≤ 4 * 19.5 * 5.908 := by
  rw [reductionTest_A]; norm_num

theorem rowOne_a4 (hX2 : D.x 0 ^ 2 ≤ 6.76) :
    ((reductionTest (3/10) 3 C D).A 4 * D.x 0 / 8) ^ 2 ≤ 1.55 * 19.5 := by
  have hA4 : (reductionTest (3/10) 3 C D).A 4 = -16.785 := by rw [reductionTest_A]; norm_num
  rw [hA4]; nlinarith [hX2]

theorem rowOne_a6 (hX2 : D.x 0 ^ 2 ≤ 6.76) :
    ((reductionTest (3/10) 3 C D).A 6 * D.x 0 / 8) ^ 2 ≤ 12.02 := by
  have hA6 : (reductionTest (3/10) 3 C D).A 6 = -10.665 := by rw [reductionTest_A]; norm_num
  rw [hA6]; nlinarith [hX2]

theorem rowOne_a8 (hX2 : D.x 0 ^ 2 ≤ 6.76) : ∀ j, 8 ≤ j →
    ((reductionTest (3/10) 3 C D).A j * D.x 0 / 8) ^ 2 ≤ (0.07 * sphericalEigenvalue 6 j) ^ 2 := by
  intro j hj
  rw [reductionTest_A, sub_sub]
  exact rowA_tail (a0 := 11.16 + 45.15 * (3/10)) (by norm_num) (by norm_num) hX2 hj

theorem rowOne_hA : ∀ j, 2 ≤ j →
    |(reductionTest (3/10) 3 C D).A j| ≤ 40 * sphericalEigenvalue 6 j := by
  intro j hj
  rw [reductionTest_A, sub_sub]
  exact rowA_abs (a0 := 11.16 + 45.15 * (3/10)) (by norm_num) (by norm_num) hj

theorem rowOne_hQ (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) : ∀ j, 4 ≤ j →
    (reductionTest (3/10) 3 C D).Q j
      ≤ ((reductionTest (3/10) 3 C D).H + 0.3 + 8 * (reductionTest (3/10) 3 C D).G
          + (reductionTest (3/10) 3 C D).JStar + 137 * (reductionTest (3/10) 3 C D).L₀)
        * sphericalEigenvalue 6 j := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (3/10) 3 C D (by norm_num)
  have hG0 : 0 ≤ (reductionTest (3/10) 3 C D).G := by rw [hG]; norm_num
  have hJ0 : 0 ≤ (reductionTest (3/10) 3 C D).JStar := by rw [hJ]; norm_num
  have hL0 : 0 ≤ (reductionTest (3/10) 3 C D).L₀ := by rw [hL₀]; norm_num
  have hH0 : 0 ≤ (reductionTest (3/10) 3 C D).H :=
    le_trans (by nlinarith [hd0] : (0:ℝ) ≤ (3/10) * (361/16 + 849/800 * spread D.x) / 18
      + spread D.x / 50) (rowOne_H_lb (C := C) (σ := 3) rfl hz.le hw0)
  intro j hj
  exact Q_le (reductionTest (3/10) 3 C D) hG0 hJ0 hL0 hH0 hd0 h.X_nonneg (by omega)

theorem rowOne_q4 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    (5.908 : ℝ) + 1.55 ≤ (reductionTest (3/10) 3 C D).Q 4 - (reductionTest (3/10) 3 C D).Vc := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (3/10) 3 C D (by norm_num)
  have hHlb := rowOne_H_lb (C := C) (σ := 3) rfl hz.le hw0
  have hVub := rowOne_Vc_le C hd0
  rw [Q_four, hG, hL₀, hJ, show (reductionTest (3/10) 3 C D).D = D from rfl]
  nlinarith [hHlb, hVub, hI.X_lt.le, hI.spread_lt.le, h.X_nonneg, hd0]

theorem rowOne_q6 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    (1 : ℝ) + 19.5 ≤ (reductionTest (3/10) 3 C D).Q 6 - (reductionTest (3/10) 3 C D).Vc := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (3/10) 3 C D (by norm_num)
  have hHlb := rowOne_H_lb (C := C) (σ := 3) rfl hz.le hw0
  have hVub := rowOne_Vc_le C hd0
  rw [Q_six, hG, hL₀, hJ, show (reductionTest (3/10) 3 C D).D = D from rfl]
  nlinarith [hHlb, hVub, hI.X_lt.le, hI.spread_lt.le, h.X_nonneg, hd0]

theorem rowOne_q8 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    (0.07 : ℝ) * 104 + 12.02 ≤ (reductionTest (3/10) 3 C D).Q 8 - (reductionTest (3/10) 3 C D).Vc := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (3/10) 3 C D (by norm_num)
  have hG0 : 0 ≤ (reductionTest (3/10) 3 C D).G := by rw [hG]; norm_num
  have hJ0 : 0 ≤ (reductionTest (3/10) 3 C D).JStar := by rw [hJ]; norm_num
  have hL0 : 0 ≤ (reductionTest (3/10) 3 C D).L₀ := by rw [hL₀]; norm_num
  have hHlb := rowOne_H_lb (C := C) (σ := 3) rfl hz.le hw0
  have hHc : (361 : ℝ) / 960 ≤ (reductionTest (3/10) 3 C D).H := le_trans (by nlinarith [hd0]) hHlb
  have hVub := rowOne_Vc_le C hd0
  have h8 := Q_ge (reductionTest (3/10) 3 C D) hG0 hJ0 hL0 8
  have hlam8 : sphericalEigenvalue 6 8 = 104 := by simp only [sphericalEigenvalue]; norm_num
  rw [hlam8, hG, hL₀, show (reductionTest (3/10) 3 C D).D = D from rfl] at h8
  linarith [h8, hVub, hI.X_lt.le, hI.spread_lt.le, h.X_nonneg, hd0,
    mul_le_mul_of_nonneg_right hHc (show (0:ℝ) ≤ (104:ℝ) - 24 by norm_num)]

theorem rowOne_q10 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) : ∀ j, 10 ≤ j →
    (0.14 : ℝ) * sphericalEigenvalue 6 j
      ≤ (reductionTest (3/10) 3 C D).Q j - (reductionTest (3/10) 3 C D).Vc := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (3/10) 3 C D (by norm_num)
  have hG0 : 0 ≤ (reductionTest (3/10) 3 C D).G := by rw [hG]; norm_num
  have hJ0 : 0 ≤ (reductionTest (3/10) 3 C D).JStar := by rw [hJ]; norm_num
  have hL0 : 0 ≤ (reductionTest (3/10) 3 C D).L₀ := by rw [hL₀]; norm_num
  have hHlb := rowOne_H_lb (C := C) (σ := 3) rfl hz.le hw0
  have hVub := rowOne_Vc_le C hd0
  have hHc : (361 : ℝ) / 960 ≤ (reductionTest (3/10) 3 C D).H := le_trans (by nlinarith [hd0]) hHlb
  intro j hj
  have hjge := Q_ge (reductionTest (3/10) 3 C D) hG0 hJ0 hL0 j
  rw [hG, hL₀, show (reductionTest (3/10) 3 C D).D = D from rfl] at hjge
  have hlam : (150 : ℝ) ≤ sphericalEigenvalue 6 j :=
    le_trans (by simp only [sphericalEigenvalue]; norm_num) (eig6_mono hj)
  linarith [hjge, hVub, hI.X_lt.le, hI.spread_lt.le, h.X_nonneg, hd0, hlam,
    mul_le_mul_of_nonneg_right hHc (by linarith [hlam] : (0:ℝ) ≤ sphericalEigenvalue 6 j - 24)]

/-- The even-degree absorption for row one (`β = 3/10`, `σ = 3`). -/
theorem rowOne_even (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    -(19.5 * rowDefect (reductionTest (3/10) 3 C D) * (reductionTest (3/10) 3 C D).D.q 2)
      ≤ (∑' i : ℕ, (reductionTest (3/10) 3 C D).Q (2 * i + 4)
            * (reductionTest (3/10) 3 C D).D.q (2 * i + 4))
        - (reductionTest (3/10) 3 C D).Vc * (reductionTest (3/10) 3 C D).D.U
        + ∑' i : ℕ, (reductionTest (3/10) 3 C D).A (2 * i + 2)
            * (reductionTest (3/10) 3 C D).D.N (2 * i + 2) := by
  have hd0 : 0 ≤ spread D.x := by simp only [spread]; positivity
  have hX2 : D.x 0 ^ 2 ≤ 6.76 := by nlinarith [hI.X_lt.le, h.X_nonneg]
  exact even_degrees_ge (K := reductionTest (3/10) 3 C D) (κ₄ := 5.908) (p₄ := 1.55) (p₆ := 19.5)
    (ρ₆ := 12.02) (r := 19.5)
    (M := 40) h hd0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (rowOne_Vc_nonneg C hd0) (rowOne_a2 C) (rowOne_a4 C hX2) (rowOne_a6 C hX2)
    (rowOne_a8 C hX2) (rowOne_q4 C h hI) (rowOne_q6 C h hI) (rowOne_q8 C h hI) (rowOne_q10 C h hI)
    (rowOne_hA C) (rowOne_hQ C h hI)

/-- The degree-two coefficient bound for row one (`β = 3/10`, `σ = 3`). -/
theorem rowOne_Q2 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    1.4673 - 1.1482 * D.z - 2.9481 * spread D.x
      ≤ (reductionTest (3/10) 3 C D).Q₂ - (reductionTest (3/10) 3 C D).Vc
        - 19.5 * rowDefect (reductionTest (3/10) 3 C D) := by
  obtain ⟨hz, -, -, -, -, hwz, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  have hVub := rowOne_Vc_le C hd0
  have hθ := h.θ_nonneg
  have hDeq : (reductionTest (3/10) 3 C D).D = D := rfl
  have hθcoeff : (0:ℝ) ≤ 486/125 - 187433/198000 * (3/10) - 19.5 * (0.146 + 0.056 * (D.x 0 - 2)) := by
    nlinarith [hI.X_lt.le]
  rw [reductionTest_Q₂, reductionTest_H]
  simp only [rowDefect, hDeq]
  nlinarith [hwz, hI.X_lt.le, hθ, hVub, hd0, hz.le, mul_nonneg hθcoeff hθ]

end RowOne

end HarmonicMap
