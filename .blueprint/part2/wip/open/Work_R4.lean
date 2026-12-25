module

public import P2.Work_R2

@[expose] public section

namespace HarmonicMap

open scoped Topology

variable {D : SixHarmonics}

/-- `8 q_2 ≤ R₀`, from `v_* ≤ 1` and `U ≥ 0`. -/
theorem eight_q2_le_R0 (h : D.Coupled) : 8 * D.q 2 ≤ D.R₀ := by
  have hUnn : 0 ≤ D.U := tsum_nonneg fun i => h.q_nonneg _
  have he0 : 0 ≤ D.eStar := by
    simp only [SixScalars.eStar]; exact div_nonneg h.B_nonneg h.t_pos.le
  have hR0pos : 0 < D.R₀ := by simp only [SixScalars.R₀]; linarith [he0]
  have hvr : D.vStar * D.R₀ = 8 * D.q 2 + 30 * D.U := by
    rw [show D.vStar = (8 * D.q 2 + 30 * D.U) / D.R₀ from rfl]; field_simp
  nlinarith [h.v_le, hR0pos, hUnn, hvr, mul_le_mul_of_nonneg_right h.v_le hR0pos.le]

/-- The even-degree cost of (E.12) for row one is at least `-R₀ E` for the auxiliary cost `E`. -/
theorem rowOne_evenCost_ge (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) (C : ℝ) {E : ℝ}
    (hEnn : 0 ≤ E) (hEge8 : 1.1482 * D.z + 2.9481 * spread D.x - 1.4673 ≤ 8 * E) :
    -((1 + 6 * D.eStar) * E)
      ≤ -(reductionTest (3/10) 3 C D).Vc * (D.q 2 + D.U)
        + (reductionTest (3/10) 3 C D).Q₂ * D.q 2
        + (∑' i : ℕ, (reductionTest (3/10) 3 C D).Q (2 * i + 4) * D.q (2 * i + 4))
        + ∑' i : ℕ, (reductionTest (3/10) 3 C D).A (2 * i + 2) * D.N (2 * i + 2) := by
  have hDeq : (reductionTest (3/10) 3 C D).D = D := rfl
  have hR0 : D.R₀ = 1 + 6 * D.eStar := rfl
  have hq2nn : 0 ≤ D.q 2 := h.q_nonneg 2
  have h8q2 := eight_q2_le_R0 h
  have e1 := rowOne_even C h hI
  have e2 := rowOne_Q2 C h hI
  rw [hDeq] at e1
  rw [← hR0]
  have hA : ((reductionTest (3/10) 3 C D).Q₂ - (reductionTest (3/10) 3 C D).Vc
        - 19.5 * rowDefect (reductionTest (3/10) 3 C D)) * D.q 2
      ≤ -(reductionTest (3/10) 3 C D).Vc * (D.q 2 + D.U)
        + (reductionTest (3/10) 3 C D).Q₂ * D.q 2
        + (∑' i : ℕ, (reductionTest (3/10) 3 C D).Q (2 * i + 4) * D.q (2 * i + 4))
        + ∑' i : ℕ, (reductionTest (3/10) 3 C D).A (2 * i + 2) * D.N (2 * i + 2) := by
    nlinarith only [e1]
  have hB : -(8 * E * D.q 2) ≤ ((reductionTest (3/10) 3 C D).Q₂ - (reductionTest (3/10) 3 C D).Vc
        - 19.5 * rowDefect (reductionTest (3/10) 3 C D)) * D.q 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right e2 hq2nn, mul_le_mul_of_nonneg_right hEge8 hq2nn]
  have hC : -(D.R₀ * E) ≤ -(8 * E * D.q 2) := by
    nlinarith only [mul_le_mul_of_nonneg_right h8q2 hEnn]
  linarith only [hA, hB, hC]

/-- Row A/B assembled lower bound for the comparison sum (`β = 3/10`, `σ = 3`). -/
theorem rowOne_ge (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) {C P : ℝ}
    (_hP0 : 0 ≤ P) (hP1 : P ≤ 0.0782)
    (hP : (reductionTest (3/10) 3 C D).projectionCost ≤ D.R₀ * P) :
    ∃ E, (E = 0 ∨ E = (1.1482 * D.z + 2.9481 * spread D.x - 1.4673) / 8) ∧
      0.55486 * D.z ^ 2 - 0.2440 * D.z - 0.01841 + 0.155625 * spread D.x
          + 0.308 * spreadGain D.x * spread D.x - 0.0376875 * (spread D.x * D.z)
          - D.z * P - D.z * E
        ≤ D.z * (reductionTest (3/10) 3 C D).sum := by
  obtain ⟨hz, hz16, he0, -, hw0, -, hd0, -, -, -, -, -, -, -, hm, -⟩ := reduction_facts D h hI
  have hDeq : (reductionTest (3/10) 3 C D).D = D := rfl
  have hR0 : D.R₀ = 1 + 6 * D.eStar := rfl
  have hβv : (reductionTest (3/10) 3 C D).P.β = 3/10 := rfl
  have hσv : (reductionTest (3/10) 3 C D).P.σ = (3 : ℝ) := rfl
  have hzm : D.z * D.m = spread D.x := by rw [hm]; field_simp
  refine ⟨max 0 ((1.1482 * D.z + 2.9481 * spread D.x - 1.4673) / 8), max_choice _ _, ?_⟩
  set E := max 0 ((1.1482 * D.z + 2.9481 * spread D.x - 1.4673) / 8) with hEdef
  have hEnn : 0 ≤ E := le_max_left _ _
  have hEge8 : 1.1482 * D.z + 2.9481 * spread D.x - 1.4673 ≤ 8 * E := by
    have := le_max_right 0 ((1.1482 * D.z + 2.9481 * spread D.x - 1.4673) / 8); linarith [this]
  have hEub : E ≤ 0.5438 := by
    rw [hEdef]; exact max_le (by norm_num) (by nlinarith only [hz16, hI.spread_lt.le])
  -- (1) the `F₀` block
  have hF0z : D.z * (reductionTest (3/10) 3 C D).F₀
      = 339769/245025 * D.z + 89730137/48514950 * D.z ^ 2 - 27/440 := by
    rw [reductionTest_F₀]; field_simp
  have bT1 : 0.55486 * D.z ^ 2 - 0.2440 * D.z - 0.01841
      ≤ D.z * ((reductionTest (3/10) 3 C D).P.β * (reductionTest (3/10) 3 C D).F₀ - 0.66) := by
    have he : D.z * ((reductionTest (3/10) 3 C D).P.β * (reductionTest (3/10) 3 C D).F₀ - 0.66)
        = (3/10) * (D.z * (reductionTest (3/10) 3 C D).F₀) - 0.66 * D.z := by rw [hβv]; ring
    rw [he, hF0z]; nlinarith only [hz.le, sq_nonneg D.z]
  -- (2) the moment block
  have hF1v : (reductionTest (3/10) 3 C D).P.β * (reductionTest (3/10) 3 C D).F₁
      = 0.696375 + 0.0176875 * D.z := by rw [hβv, reductionTest_F₁]; ring
  have eT2 : D.z * ((0.852 + 0.308 * spreadGain D.x - 0.02 * D.z
        - (reductionTest (3/10) 3 C D).P.β * (reductionTest (3/10) 3 C D).F₁) * D.m)
      = 0.155625 * spread D.x + 0.308 * spreadGain D.x * spread D.x
        - 0.0376875 * (spread D.x * D.z) := by
    rw [hF1v, show D.z * ((0.852 + 0.308 * spreadGain D.x - 0.02 * D.z
        - (0.696375 + 0.0176875 * D.z)) * D.m)
        = (0.852 + 0.308 * spreadGain D.x - 0.02 * D.z - (0.696375 + 0.0176875 * D.z))
          * (D.z * D.m) from by ring, hzm]
    ring
  -- (3) the odd block
  have hrOdd : 0 ≤ D.rOdd :=
    tsum_nonneg fun i => mul_nonneg
      (by simp only [sphericalEigenvalue]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i])
      (h.q_nonneg _)
  have hHlb := rowOne_H_lb (C := C) (σ := 3) rfl hz.le hw0
  have hHfac : 0 ≤ (reductionTest (3/10) 3 C D).H - 0.10 - 0.13 * (D.x 0 - 1) := by
    nlinarith only [hHlb, hd0, hI.X_lt.le]
  have bT3 : 0 ≤ D.z * (((reductionTest (3/10) 3 C D).H - 0.10 - 0.13 * (D.x 0 - 1)) * D.rOdd) :=
    mul_nonneg hz.le (mul_nonneg hHfac hrOdd)
  -- (4,5,6) the mean, projection and even blocks
  have heven := rowOne_evenCost_ge h hI C hEnn hEge8
  have hcmean : 5.991 - 0.9045 * spread D.x
      ≤ (reductionTest (3/10) 3 C D).meanCoeff
        - (reductionTest (3/10) 3 C D).P.κ * D.t * D.R₀ - (reductionTest (3/10) 3 C D).P.σ := by
    have hc7 := reductionTest_mean_ge (3/10) 3 C D (by norm_num) h hI
    rw [hσv]; nlinarith only [hc7]
  have hze : 0 ≤ D.z * D.eStar := mul_nonneg hz.le he0
  have hecoef : 0 ≤ 5.991 - 0.9045 * spread D.x - 6 * P - 6 * E := by
    linarith only [hP1, hEub, hI.spread_lt.le]
  rw [← hR0] at heven
  have hT4 : D.z * D.eStar * (5.991 - 0.9045 * spread D.x)
      ≤ D.z * (((reductionTest (3/10) 3 C D).meanCoeff
          - (reductionTest (3/10) 3 C D).P.κ * D.t * D.R₀ - (reductionTest (3/10) 3 C D).P.σ)
        * D.eStar) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcmean hze]
  have hT5 : -(D.z * (D.R₀ * P)) ≤ D.z * (-(reductionTest (3/10) 3 C D).projectionCost) := by
    nlinarith only [mul_le_mul_of_nonneg_left hP hz.le]
  have hT6 : -(D.z * (D.R₀ * E))
      ≤ D.z * (-(reductionTest (3/10) 3 C D).Vc * (D.q 2 + D.U)
          + (reductionTest (3/10) 3 C D).Q₂ * D.q 2
          + (∑' i : ℕ, (reductionTest (3/10) 3 C D).Q (2 * i + 4) * D.q (2 * i + 4))
          + ∑' i : ℕ, (reductionTest (3/10) 3 C D).A (2 * i + 2) * D.N (2 * i + 2)) := by
    nlinarith only [mul_le_mul_of_nonneg_left heven hz.le]
  have hcombined : -(D.z * P) - (D.z * E)
      ≤ D.z * D.eStar * (5.991 - 0.9045 * spread D.x) - D.z * (D.R₀ * P) - D.z * (D.R₀ * E) := by
    rw [hR0]; nlinarith only [mul_nonneg hze hecoef]
  have bT456 : -(D.z * P) - (D.z * E)
      ≤ D.z * (((reductionTest (3/10) 3 C D).meanCoeff
            - (reductionTest (3/10) 3 C D).P.κ * D.t * D.R₀ - (reductionTest (3/10) 3 C D).P.σ)
          * D.eStar)
        + D.z * (-(reductionTest (3/10) 3 C D).projectionCost)
        + D.z * (-(reductionTest (3/10) 3 C D).Vc * (D.q 2 + D.U)
            + (reductionTest (3/10) 3 C D).Q₂ * D.q 2
            + (∑' i : ℕ, (reductionTest (3/10) 3 C D).Q (2 * i + 4) * D.q (2 * i + 4))
            + ∑' i : ℕ, (reductionTest (3/10) 3 C D).A (2 * i + 2) * D.N (2 * i + 2)) :=
    by linarith only [hT4, hT5, hT6, hcombined]
  -- assemble
  have hfinal : D.z * (reductionTest (3/10) 3 C D).sum
      = D.z * ((reductionTest (3/10) 3 C D).P.β * (reductionTest (3/10) 3 C D).F₀ - 0.66)
        + D.z * ((0.852 + 0.308 * spreadGain D.x - 0.02 * D.z
            - (reductionTest (3/10) 3 C D).P.β * (reductionTest (3/10) 3 C D).F₁) * D.m)
        + D.z * (((reductionTest (3/10) 3 C D).H - 0.10 - 0.13 * (D.x 0 - 1)) * D.rOdd)
        + (D.z * (((reductionTest (3/10) 3 C D).meanCoeff
              - (reductionTest (3/10) 3 C D).P.κ * D.t * D.R₀ - (reductionTest (3/10) 3 C D).P.σ)
            * D.eStar)
          + D.z * (-(reductionTest (3/10) 3 C D).projectionCost)
          + D.z * (-(reductionTest (3/10) 3 C D).Vc * (D.q 2 + D.U)
              + (reductionTest (3/10) 3 C D).Q₂ * D.q 2
              + (∑' i : ℕ, (reductionTest (3/10) 3 C D).Q (2 * i + 4) * D.q (2 * i + 4))
              + ∑' i : ℕ, (reductionTest (3/10) 3 C D).A (2 * i + 2) * D.N (2 * i + 2))) := by
    rw [Comparison.sum]; simp only [hDeq]; ring
  rw [hfinal]
  linarith only [bT1, eT2, bT3, bT456]

end HarmonicMap
