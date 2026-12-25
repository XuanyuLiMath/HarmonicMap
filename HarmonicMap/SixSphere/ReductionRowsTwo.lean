module

public import HarmonicMap.SixSphere.ReductionRows

/-!
# II.4: the third row of the reduced comparison (`β = 2/5`, `σ = 2`)

`main.tex` lines 1719-1724 and 1828-1833. The even-degree absorption, the degree-two coefficient
bound and the assembled lower bound of the comparison sum (E.12) for the third row of constants.
-/

@[expose] public section

namespace HarmonicMap

open scoped Topology

variable {D : SixHarmonics}

/-- Lower bound for `H` in row C (`β = 2/5`). -/
theorem rowTwo_H_lb {β σ C : ℝ} (hβ : β = 2 / 5) (hz0 : 0 ≤ D.z) (hw0 : 0 ≤ D.w) :
    (2/5) * (361/16 + 849/800 * spread D.x) / 18 + spread D.x / 50
      ≤ (reductionTest β σ C D).H := by
  rw [reductionTest_H, hβ]
  nlinarith [hz0, hw0]

section RowTwo

variable (C : ℝ)

/-- `V_c ≥ 0`. -/
theorem rowTwo_Vc_nonneg (hd0 : 0 ≤ spread D.x) : 0 ≤ (reductionTest (2/5) 2 C D).Vc := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hVc⟩ := reductionTest_constants (2/5) 2 C D (by norm_num)
  rw [hVc]; positivity

/-- An upper bound for `V_c`. -/
theorem rowTwo_Vc_le (hd0 : 0 ≤ spread D.x) :
    (reductionTest (2/5) 2 C D).Vc ≤ 1.3234 * spread D.x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hVc⟩ := reductionTest_constants (2/5) 2 C D (by norm_num)
  rw [hVc]; nlinarith [hd0]

/-- The coefficient `A_2` of the mixed term `N_2`. -/
theorem rowTwo_a2 : (reductionTest (2/5) 2 C D).A 2 ^ 2 ≤ 4 * 19.5 * 8.654 := by
  rw [reductionTest_A]; norm_num

/-- The coefficient `A_4` with the factor `X / 8`. -/
theorem rowTwo_a4 (hX2 : D.x 0 ^ 2 ≤ 5.1529) :
    ((reductionTest (2/5) 2 C D).A 4 * D.x 0 / 8) ^ 2 ≤ 1.55 * 25 := by
  have hA4 : (reductionTest (2/5) 2 C D).A 4 = -21.3 := by rw [reductionTest_A]; norm_num
  rw [hA4]; nlinarith [hX2]

/-- The coefficient `A_6` with the factor `X / 8`. -/
theorem rowTwo_a6 (hX2 : D.x 0 ^ 2 ≤ 5.1529) :
    ((reductionTest (2/5) 2 C D).A 6 * D.x 0 / 8) ^ 2 ≤ 18.56 := by
  have hA6 : (reductionTest (2/5) 2 C D).A 6 = -15.18 := by rw [reductionTest_A]; norm_num
  rw [hA6]; nlinarith [hX2]

/-- The coefficients `A_j` for `j ≥ 8`. -/
theorem rowTwo_a8 (hX2 : D.x 0 ^ 2 ≤ 6.76) : ∀ j, 8 ≤ j →
    ((reductionTest (2/5) 2 C D).A j * D.x 0 / 8) ^ 2 ≤ (0.07 * sphericalEigenvalue 6 j) ^ 2 := by
  intro j hj
  rw [reductionTest_A, sub_sub]
  exact rowA_tail (a0 := 11.16 + 45.15 * (2/5)) (by norm_num) (by norm_num) hX2 hj

/-- The coefficients `A_j` grow at most like `λ_j`. -/
theorem rowTwo_hA : ∀ j, 2 ≤ j →
    |(reductionTest (2/5) 2 C D).A j| ≤ 40 * sphericalEigenvalue 6 j := by
  intro j hj
  rw [reductionTest_A, sub_sub]
  exact rowA_abs (a0 := 11.16 + 45.15 * (2/5)) (by norm_num) (by norm_num) hj

/-- The coefficients `Q_j` grow at most like `λ_j`. -/
theorem rowTwo_hQ (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) : ∀ j, 4 ≤ j →
    (reductionTest (2/5) 2 C D).Q j
      ≤ ((reductionTest (2/5) 2 C D).H + 0.3 + 8 * (reductionTest (2/5) 2 C D).G
          + (reductionTest (2/5) 2 C D).JStar + 137 * (reductionTest (2/5) 2 C D).L₀)
        * sphericalEigenvalue 6 j := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (2/5) 2 C D (by norm_num)
  have hG0 : 0 ≤ (reductionTest (2/5) 2 C D).G := by rw [hG]; norm_num
  have hJ0 : 0 ≤ (reductionTest (2/5) 2 C D).JStar := by rw [hJ]; norm_num
  have hL0 : 0 ≤ (reductionTest (2/5) 2 C D).L₀ := by rw [hL₀]; norm_num
  have hH0 : 0 ≤ (reductionTest (2/5) 2 C D).H :=
    le_trans (by nlinarith [hd0] : (0:ℝ) ≤ (2/5) * (361/16 + 849/800 * spread D.x) / 18
      + spread D.x / 50) (rowTwo_H_lb (C := C) (σ := 2) rfl hz.le hw0)
  intro j hj
  exact Q_le (reductionTest (2/5) 2 C D) hG0 hJ0 hL0 hH0 hd0 h.X_nonneg (by omega)

/-- The coefficient of degree four. -/
theorem rowTwo_q4 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds)
    (hX : D.x 0 ≤ 2.27) (hd : spread D.x ≤ 0.2) :
    (8.654 : ℝ) + 1.55 ≤ (reductionTest (2/5) 2 C D).Q 4 - (reductionTest (2/5) 2 C D).Vc := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (2/5) 2 C D (by norm_num)
  have hHlb := rowTwo_H_lb (C := C) (σ := 2) rfl hz.le hw0
  have hVub := rowTwo_Vc_le C hd0
  rw [Q_four, hG, hL₀, hJ, show (reductionTest (2/5) 2 C D).D = D from rfl]
  nlinarith [hHlb, hVub, hX, hd, h.X_nonneg, hd0]

/-- The coefficient of degree six. -/
theorem rowTwo_q6 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) (hX : D.x 0 ≤ 2.27) :
    (1 : ℝ) + 25 ≤ (reductionTest (2/5) 2 C D).Q 6 - (reductionTest (2/5) 2 C D).Vc := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (2/5) 2 C D (by norm_num)
  have hHlb := rowTwo_H_lb (C := C) (σ := 2) rfl hz.le hw0
  have hVub := rowTwo_Vc_le C hd0
  rw [Q_six, hG, hL₀, hJ, show (reductionTest (2/5) 2 C D).D = D from rfl]
  nlinarith [hHlb, hVub, hX, h.X_nonneg, hd0]

/-- The coefficient of degree eight. -/
theorem rowTwo_q8 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) (hX : D.x 0 ≤ 2.27) :
    (0.07 : ℝ) * 104 + 18.56
      ≤ (reductionTest (2/5) 2 C D).Q 8 - (reductionTest (2/5) 2 C D).Vc := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (2/5) 2 C D (by norm_num)
  have hG0 : 0 ≤ (reductionTest (2/5) 2 C D).G := by rw [hG]; norm_num
  have hJ0 : 0 ≤ (reductionTest (2/5) 2 C D).JStar := by rw [hJ]; norm_num
  have hL0 : 0 ≤ (reductionTest (2/5) 2 C D).L₀ := by rw [hL₀]; norm_num
  have hHlb := rowTwo_H_lb (C := C) (σ := 2) rfl hz.le hw0
  have hHc : (361 : ℝ) / 720 ≤ (reductionTest (2/5) 2 C D).H := le_trans (by nlinarith [hd0]) hHlb
  have hVub := rowTwo_Vc_le C hd0
  have h8 := Q_ge (reductionTest (2/5) 2 C D) hG0 hJ0 hL0 8
  have hlam8 : sphericalEigenvalue 6 8 = 104 := by simp only [sphericalEigenvalue]; norm_num
  rw [hlam8, hG, hL₀, show (reductionTest (2/5) 2 C D).D = D from rfl] at h8
  linarith [h8, hVub, hX, h.X_nonneg, hd0,
    mul_le_mul_of_nonneg_right hHc (show (0:ℝ) ≤ (104:ℝ) - 24 by norm_num)]

/-- The coefficients of degree at least ten. -/
theorem rowTwo_q10 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds)
    (hX : D.x 0 ≤ 2.27) (hd : spread D.x ≤ 0.2) : ∀ j, 10 ≤ j →
    (0.14 : ℝ) * sphericalEigenvalue 6 j
      ≤ (reductionTest (2/5) 2 C D).Q j - (reductionTest (2/5) 2 C D).Vc := by
  obtain ⟨hz, -, -, -, hw0, -, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  obtain ⟨hG, hL₀, hJ, -, -, -, -, -, -, -, -⟩ := reductionTest_constants (2/5) 2 C D (by norm_num)
  have hG0 : 0 ≤ (reductionTest (2/5) 2 C D).G := by rw [hG]; norm_num
  have hJ0 : 0 ≤ (reductionTest (2/5) 2 C D).JStar := by rw [hJ]; norm_num
  have hL0 : 0 ≤ (reductionTest (2/5) 2 C D).L₀ := by rw [hL₀]; norm_num
  have hHlb := rowTwo_H_lb (C := C) (σ := 2) rfl hz.le hw0
  have hVub := rowTwo_Vc_le C hd0
  have hHc : (361 : ℝ) / 720 ≤ (reductionTest (2/5) 2 C D).H := le_trans (by nlinarith [hd0]) hHlb
  intro j hj
  have hjge := Q_ge (reductionTest (2/5) 2 C D) hG0 hJ0 hL0 j
  rw [hG, hL₀, show (reductionTest (2/5) 2 C D).D = D from rfl] at hjge
  have hlam : (150 : ℝ) ≤ sphericalEigenvalue 6 j :=
    le_trans (by simp only [sphericalEigenvalue]; norm_num) (eig6_mono hj)
  linarith [hjge, hVub, hX, hd, h.X_nonneg, hd0, hlam,
    mul_le_mul_of_nonneg_right hHc (by linarith [hlam] : (0:ℝ) ≤ sphericalEigenvalue 6 j - 24)]

/-- The even-degree absorption for row C (`β = 2/5`, `σ = 2`). -/
theorem rowTwo_even (h : D.Coupled) (hI : D.toSixScalars.InitialBounds)
    (hX : D.x 0 ≤ 2.27) (hd : spread D.x ≤ 0.2) :
    -(19.5 * rowDefect (reductionTest (2/5) 2 C D) * (reductionTest (2/5) 2 C D).D.q 2)
      ≤ (∑' i : ℕ, (reductionTest (2/5) 2 C D).Q (2 * i + 4)
            * (reductionTest (2/5) 2 C D).D.q (2 * i + 4))
        - (reductionTest (2/5) 2 C D).Vc * (reductionTest (2/5) 2 C D).D.U
        + ∑' i : ℕ, (reductionTest (2/5) 2 C D).A (2 * i + 2)
            * (reductionTest (2/5) 2 C D).D.N (2 * i + 2) := by
  have hd0 : 0 ≤ spread D.x := by simp only [spread]; positivity
  have hX2 : D.x 0 ^ 2 ≤ 5.1529 := by nlinarith [hX, h.X_nonneg]
  have hX676 : D.x 0 ^ 2 ≤ 6.76 := le_trans hX2 (by norm_num)
  exact even_degrees_ge (K := reductionTest (2/5) 2 C D) (κ₄ := 8.654) (p₄ := 1.55) (p₆ := 25)
    (ρ₆ := 18.56) (r := 19.5)
    (M := 40) h hd0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (rowTwo_Vc_nonneg C hd0) (rowTwo_a2 C) (rowTwo_a4 C hX2) (rowTwo_a6 C hX2)
    (rowTwo_a8 C hX676) (rowTwo_q4 C h hI hX hd) (rowTwo_q6 C h hI hX) (rowTwo_q8 C h hI hX)
    (rowTwo_q10 C h hI hX hd) (rowTwo_hA C) (rowTwo_hQ C h hI)

/-- The degree-two coefficient bound for row C (`β = 2/5`, `σ = 2`). -/
theorem rowTwo_Q2 (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) (hX : D.x 0 ≤ 2.27) :
    1.9364 - 1.5309 * D.z - 3.6703 * spread D.x
      ≤ (reductionTest (2/5) 2 C D).Q₂ - (reductionTest (2/5) 2 C D).Vc
        - 19.5 * rowDefect (reductionTest (2/5) 2 C D) := by
  obtain ⟨hz, -, -, -, -, hwz, hd0, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D h hI
  have hVub := rowTwo_Vc_le C hd0
  have hθ := h.θ_nonneg
  have hDeq : (reductionTest (2/5) 2 C D).D = D := rfl
  have hθcoeff : (0 : ℝ) ≤ 486/125 - 187433/198000 * (2/5)
      - 19.5 * (0.146 + 0.056 * (D.x 0 - 2)) := by
    nlinarith [hX]
  rw [reductionTest_Q₂, reductionTest_H]
  simp only [rowDefect, hDeq]
  nlinarith [hwz, hX, hθ, hVub, hd0, hz.le, mul_nonneg hθcoeff hθ]

end RowTwo

/-- The even-degree cost of (E.12) for row C is nonnegative. -/
theorem rowTwo_evenCost_nonneg (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) (C : ℝ)
    (hX : D.x 0 ≤ 2.27) (hz' : D.z ≤ 0.54) (hd : spread D.x ≤ 0.2) :
    0 ≤ -(reductionTest (2/5) 2 C D).Vc * (D.q 2 + D.U)
        + (reductionTest (2/5) 2 C D).Q₂ * D.q 2
        + (∑' i : ℕ, (reductionTest (2/5) 2 C D).Q (2 * i + 4) * D.q (2 * i + 4))
        + ∑' i : ℕ, (reductionTest (2/5) 2 C D).A (2 * i + 2) * D.N (2 * i + 2) := by
  have hDeq : (reductionTest (2/5) 2 C D).D = D := rfl
  have hq2nn : 0 ≤ D.q 2 := h.q_nonneg 2
  have e1 := rowTwo_even C h hI hX hd
  have e2 := rowTwo_Q2 C h hI hX
  rw [hDeq] at e1
  have hq2coeff : 0 ≤ 1.9364 - 1.5309 * D.z - 3.6703 * spread D.x := by linarith only [hz', hd]
  have hA : ((reductionTest (2/5) 2 C D).Q₂ - (reductionTest (2/5) 2 C D).Vc
        - 19.5 * rowDefect (reductionTest (2/5) 2 C D)) * D.q 2
      ≤ -(reductionTest (2/5) 2 C D).Vc * (D.q 2 + D.U)
        + (reductionTest (2/5) 2 C D).Q₂ * D.q 2
        + (∑' i : ℕ, (reductionTest (2/5) 2 C D).Q (2 * i + 4) * D.q (2 * i + 4))
        + ∑' i : ℕ, (reductionTest (2/5) 2 C D).A (2 * i + 2) * D.N (2 * i + 2) := by
    nlinarith only [e1]
  have hB : (0 : ℝ) ≤ ((reductionTest (2/5) 2 C D).Q₂ - (reductionTest (2/5) 2 C D).Vc
        - 19.5 * rowDefect (reductionTest (2/5) 2 C D)) * D.q 2 :=
    mul_nonneg (le_trans hq2coeff e2) hq2nn
  linarith only [hA, hB]

/-- Row C assembled lower bound for the comparison sum (`β = 2/5`, `σ = 2`). -/
theorem rowTwo_ge (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) {C : ℝ}
    (hX : D.x 0 ≤ 2.27) (hz' : D.z ≤ 0.54) (hd : spread D.x ≤ 0.2)
    (hP : (reductionTest (2 / 5) 2 C D).projectionCost ≤ D.R₀ * (0.0283 * D.z)) :
    0.73981 * D.z ^ 2 - 0.10534 * D.z - 0.02455 - 0.0765 * spread D.x
        + 0.308 * spreadGain D.x * spread D.x - 0.04359 * (spread D.x * D.z)
        - 0.0283 * D.z ^ 2 + 11 * (D.z * D.eStar)
      ≤ D.z * (reductionTest (2/5) 2 C D).sum := by
  obtain ⟨hz, _, he0, -, hw0, -, hd0, -, -, -, -, -, -, -, hm, -⟩ := reduction_facts D h hI
  have hDeq : (reductionTest (2/5) 2 C D).D = D := rfl
  have hR0 : D.R₀ = 1 + 6 * D.eStar := rfl
  have hβv : (reductionTest (2/5) 2 C D).P.β = 2/5 := rfl
  have hσv : (reductionTest (2/5) 2 C D).P.σ = (2 : ℝ) := rfl
  have hzm : D.z * D.m = spread D.x := by rw [hm]; field_simp
  -- (1) the `F₀` block
  have hF0z : D.z * (reductionTest (2/5) 2 C D).F₀
      = 339769/245025 * D.z + 89730137/48514950 * D.z ^ 2 - 27/440 := by
    rw [reductionTest_F₀]; field_simp
  have bT1 : 0.73981 * D.z ^ 2 - 0.10534 * D.z - 0.02455
      ≤ D.z * ((reductionTest (2/5) 2 C D).P.β * (reductionTest (2/5) 2 C D).F₀ - 0.66) := by
    have he : D.z * ((reductionTest (2/5) 2 C D).P.β * (reductionTest (2/5) 2 C D).F₀ - 0.66)
        = (2/5) * (D.z * (reductionTest (2/5) 2 C D).F₀) - 0.66 * D.z := by rw [hβv]; ring
    rw [he, hF0z]; nlinarith only [hz.le, sq_nonneg D.z]
  -- (2) the moment block
  have hF1v : (reductionTest (2/5) 2 C D).P.β * (reductionTest (2/5) 2 C D).F₁
      = 0.9285 + 283/12000 * D.z := by rw [hβv, reductionTest_F₁]; ring
  have eT2 : D.z * ((0.852 + 0.308 * spreadGain D.x - 0.02 * D.z
        - (reductionTest (2/5) 2 C D).P.β * (reductionTest (2/5) 2 C D).F₁) * D.m)
      = -0.0765 * spread D.x + 0.308 * spreadGain D.x * spread D.x
        - 523/12000 * (spread D.x * D.z) := by
    rw [hF1v, show D.z * ((0.852 + 0.308 * spreadGain D.x - 0.02 * D.z
        - (0.9285 + 283/12000 * D.z)) * D.m)
        = (0.852 + 0.308 * spreadGain D.x - 0.02 * D.z - (0.9285 + 283/12000 * D.z))
          * (D.z * D.m) from by ring, hzm]
    ring
  -- (3) the odd block
  have hrOdd : 0 ≤ D.rOdd :=
    tsum_nonneg fun i => mul_nonneg
      (by simp only [sphericalEigenvalue]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i])
      (h.q_nonneg _)
  have hHlb := rowTwo_H_lb (C := C) (σ := 2) rfl hz.le hw0
  have hHfac : 0 ≤ (reductionTest (2/5) 2 C D).H - 0.10 - 0.13 * (D.x 0 - 1) := by
    nlinarith only [hHlb, hd0, hI.X_lt.le]
  have bT3 : 0 ≤ D.z * (((reductionTest (2/5) 2 C D).H - 0.10 - 0.13 * (D.x 0 - 1)) * D.rOdd) :=
    mul_nonneg hz.le (mul_nonneg hHfac hrOdd)
  -- (4,5,6) the mean, projection and even blocks
  have hevenC := rowTwo_evenCost_nonneg h hI C hX hz' hd
  have hcmean : 11.308 - 1.046 * spread D.x
      ≤ (reductionTest (2/5) 2 C D).meanCoeff
        - (reductionTest (2/5) 2 C D).P.κ * D.t * D.R₀ - (reductionTest (2/5) 2 C D).P.σ := by
    have hc7 := reductionTest_mean_ge (2/5) 2 C D (by norm_num) h hI
    rw [hσv]; nlinarith only [hc7]
  have hze : 0 ≤ D.z * D.eStar := mul_nonneg hz.le he0
  have hecoefC : 0 ≤ 0.308 - 1.046 * spread D.x - 6 * 0.0283 * D.z := by linarith only [hz', hd]
  have hT4 : D.z * D.eStar * (11.308 - 1.046 * spread D.x)
      ≤ D.z * (((reductionTest (2/5) 2 C D).meanCoeff
          - (reductionTest (2/5) 2 C D).P.κ * D.t * D.R₀ - (reductionTest (2/5) 2 C D).P.σ)
        * D.eStar) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcmean hze]
  have hT5 : -(D.z * (D.R₀ * (0.0283 * D.z)))
      ≤ D.z * (-(reductionTest (2/5) 2 C D).projectionCost) := by
    nlinarith only [mul_le_mul_of_nonneg_left hP hz.le]
  have hT6 : (0 : ℝ) ≤ D.z * (-(reductionTest (2/5) 2 C D).Vc * (D.q 2 + D.U)
          + (reductionTest (2/5) 2 C D).Q₂ * D.q 2
          + (∑' i : ℕ, (reductionTest (2/5) 2 C D).Q (2 * i + 4) * D.q (2 * i + 4))
          + ∑' i : ℕ, (reductionTest (2/5) 2 C D).A (2 * i + 2) * D.N (2 * i + 2)) :=
    mul_nonneg hz.le hevenC
  have hcombined : -0.0283 * D.z ^ 2 + 11 * (D.z * D.eStar)
      ≤ D.z * D.eStar * (11.308 - 1.046 * spread D.x) - D.z * (D.R₀ * (0.0283 * D.z)) := by
    rw [hR0]; nlinarith only [mul_nonneg hze hecoefC]
  have bT456 : -0.0283 * D.z ^ 2 + 11 * (D.z * D.eStar)
      ≤ D.z * (((reductionTest (2/5) 2 C D).meanCoeff
            - (reductionTest (2/5) 2 C D).P.κ * D.t * D.R₀ - (reductionTest (2/5) 2 C D).P.σ)
          * D.eStar)
        + D.z * (-(reductionTest (2/5) 2 C D).projectionCost)
        + D.z * (-(reductionTest (2/5) 2 C D).Vc * (D.q 2 + D.U)
            + (reductionTest (2/5) 2 C D).Q₂ * D.q 2
            + (∑' i : ℕ, (reductionTest (2/5) 2 C D).Q (2 * i + 4) * D.q (2 * i + 4))
            + ∑' i : ℕ, (reductionTest (2/5) 2 C D).A (2 * i + 2) * D.N (2 * i + 2)) :=
    by linarith only [hT4, hT5, hT6, hcombined]
  -- assemble
  have hfinal : D.z * (reductionTest (2/5) 2 C D).sum
      = D.z * ((reductionTest (2/5) 2 C D).P.β * (reductionTest (2/5) 2 C D).F₀ - 0.66)
        + D.z * ((0.852 + 0.308 * spreadGain D.x - 0.02 * D.z
            - (reductionTest (2/5) 2 C D).P.β * (reductionTest (2/5) 2 C D).F₁) * D.m)
        + D.z * (((reductionTest (2/5) 2 C D).H - 0.10 - 0.13 * (D.x 0 - 1)) * D.rOdd)
        + (D.z * (((reductionTest (2/5) 2 C D).meanCoeff
              - (reductionTest (2/5) 2 C D).P.κ * D.t * D.R₀ - (reductionTest (2/5) 2 C D).P.σ)
            * D.eStar)
          + D.z * (-(reductionTest (2/5) 2 C D).projectionCost)
          + D.z * (-(reductionTest (2/5) 2 C D).Vc * (D.q 2 + D.U)
              + (reductionTest (2/5) 2 C D).Q₂ * D.q 2
              + (∑' i : ℕ, (reductionTest (2/5) 2 C D).Q (2 * i + 4) * D.q (2 * i + 4))
              + ∑' i : ℕ, (reductionTest (2/5) 2 C D).A (2 * i + 2) * D.N (2 * i + 2))) := by
    rw [Comparison.sum]; simp only [hDeq]; ring
  rw [hfinal]
  linarith only [bT1, eT2, bT3, bT456, mul_nonneg hd0 hz.le]

end HarmonicMap
