module

public import P2.Work_R3
public import P2.Work_R4

@[expose] public section

namespace HarmonicMap

open scoped Topology

variable {D : SixHarmonics}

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
    (hP : (reductionTest (2/5) 2 C D).projectionCost ≤ D.R₀ * (0.0283 * D.z)) :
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
