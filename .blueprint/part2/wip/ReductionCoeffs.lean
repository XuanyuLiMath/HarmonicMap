module

public import P2.Reduction

/-!
# The constants of the reduced test of chapter II.4

`main.tex` lines 1677–1917. With the test (E.10) (`firstTest`) and the constants `reductionParams`,
the coefficients of the comparison (E.12) take the closed forms collected here (Step 1 of the
argument, `main.tex` lines 1685–1724). The degree coefficients `Q_j`, `A_j` of (E.12) are also given
in closed form, together with the generic lower and upper bounds `Q_ge`, `Q_le` for `Q_j`.

`reduction_facts` records the elementary consequences of (E.1) used throughout the chapter;
`reductionTest_mean_ge` is the lower bound for the mean (Step 2); `projectionCost_le` is the bound
for the projection cost (Step 3).
-/

@[expose] public section

namespace HarmonicMap

/-- The constants of the test (E.10): `D_c = 55/4`, `P_c = 175/4`, `Y_c = 75/2`, `C₁ = 109/8`,
`A' = 3/10`, `T₀ = 849/800`, `α = 11881/2420`, `T_f = 1631/16`, and `D_p(t) = 55/4 - 5 t`. -/
theorem firstTest_coeffs :
    firstTest.Dc = 55 / 4 ∧ firstTest.Pc = 175 / 4 ∧ firstTest.Yc = 75 / 2
      ∧ firstTest.C₁ = 109 / 8 ∧ firstTest.b₂ = 9 / 16 ∧ firstTest.A' = 3 / 10
      ∧ firstTest.h₀ = 69 / 200 ∧ firstTest.T₀ = 849 / 800 ∧ firstTest.L = 361 / 16
      ∧ firstTest.τ = 4 / 11 ∧ firstTest.δz = 61 / 198 ∧ firstTest.α = 11881 / 2420
      ∧ firstTest.Ds = 27 / 440 ∧ firstTest.Tf = 1631 / 16 ∧ firstTest.K₁ = 35 / 4
      ∧ ∀ t, firstTest.Dp t = 55 / 4 - 5 * t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t => ?_⟩ <;>
    simp only [firstTest, TestCoeffs.Dc, TestCoeffs.Pc, TestCoeffs.Yc, TestCoeffs.C₁,
      TestCoeffs.b₂, TestCoeffs.A', TestCoeffs.h₀, TestCoeffs.T₀, TestCoeffs.L, TestCoeffs.τ,
      TestCoeffs.δz, TestCoeffs.α, TestCoeffs.Ds, TestCoeffs.Tf, TestCoeffs.K₁, TestCoeffs.Dp] <;>
    norm_num

variable (β σ C : ℝ) (D : SixHarmonics)

/-- The constants of the reduced comparison, as functions of `β` (`main.tex` lines 1685–1698):
`G = .36 + 1.06125 β`, `L₀ = .3 β`, `J_* = 6.21 β`, `L_c = 58.125 β`, `W = 11.16 + 32.73 β`,
`D_H = 14.085 β`, `D_- = 9.15 β`, `A_f = 12.53125 β`, `D_F = (89703/3208) β`, `D₀` and `V_c`. -/
theorem reductionTest_constants (hβ : 0 < β) :
    (reductionTest β σ C D).G = 0.36 + 1.06125 * β
      ∧ (reductionTest β σ C D).L₀ = 0.3 * β
      ∧ (reductionTest β σ C D).JStar = 6.21 * β
      ∧ (reductionTest β σ C D).Lc = 58.125 * β
      ∧ (reductionTest β σ C D).W = 11.16 + 32.73 * β
      ∧ (reductionTest β σ C D).DH = 14.085 * β
      ∧ (reductionTest β σ C D).Dm = 9.15 * β
      ∧ (reductionTest β σ C D).Af = 12.53125 * β
      ∧ (reductionTest β σ C D).DF = 89703 / 3208 * β
      ∧ (reductionTest β σ C D).D₀ = (0.36 + 1.06125 * β) / C - 72075 / 16384 * (β * D.vStar)
      ∧ (reductionTest β σ C D).Vc
          = (11.16 + 32.73 * β) ^ 2 * (0.018 * spread D.x) / (4 * σ) := by
  have hG : (reductionTest β σ C D).G = 0.36 + 1.06125 * β := by
    simp only [Comparison.G, reductionTest, reductionParams, firstTest, TestCoeffs.T₀,
      TestCoeffs.b₂, TestCoeffs.h₀]; ring
  have hAf : (reductionTest β σ C D).Af = 12.53125 * β := by
    simp only [Comparison.Af, Comparison.L₀, reductionTest, reductionParams, firstTest,
      TestCoeffs.A', TestCoeffs.Tf, TestCoeffs.Pc, TestCoeffs.Yc]; ring
  refine ⟨hG, ?_, ?_, ?_, ?_, ?_, ?_, hAf, ?_, ?_, ?_⟩
  · simp only [Comparison.L₀, reductionTest, reductionParams, firstTest, TestCoeffs.A']; ring
  · simp only [Comparison.JStar, reductionTest, reductionParams, firstTest, TestCoeffs.h₀]; ring
  · simp only [Comparison.Lc, reductionTest, reductionParams, firstTest, TestCoeffs.Yc]; ring
  · simp only [Comparison.W, Comparison.L₀, Comparison.G, reductionTest, reductionParams, firstTest,
      TestCoeffs.A', TestCoeffs.T₀, TestCoeffs.b₂, TestCoeffs.h₀]; ring
  · simp only [Comparison.DH, Comparison.L₀, Comparison.JStar, reductionTest, reductionParams,
      firstTest, TestCoeffs.A', TestCoeffs.h₀]; ring
  · simp only [Comparison.Dm, Comparison.L₀, Comparison.JStar, reductionTest, reductionParams,
      firstTest, TestCoeffs.A', TestCoeffs.h₀]; ring
  · simp only [Comparison.DF]
    rw [hAf]
    simp only [Comparison.L₀, reductionTest, reductionParams, firstTest, TestCoeffs.A',
      TestCoeffs.K₁]
    field_simp [hβ.ne']
    ring
  · simp only [Comparison.D₀]
    rw [hG]
    simp only [Comparison.Lc, reductionTest, reductionParams, firstTest, TestCoeffs.Yc]
    congr 1
    field_simp [hβ.ne']
    ring
  · simp only [Comparison.Vc, Comparison.W, Comparison.L₀, Comparison.G, reductionTest,
      reductionParams, firstTest, TestCoeffs.A', TestCoeffs.T₀, TestCoeffs.b₂, TestCoeffs.h₀]
    ring

/-- The constant `B_*` of (E.11) for the reduced test, as a function of `z`, `w` and `d`
(`main.tex` line 1692). -/
theorem reductionTest_H :
    (reductionTest β σ C D).H
      = β * (361 / 16 + 6 / 25 * D.z + 36 / 25 * (D.w + D.z / 18) + 849 / 800 * spread D.x
          + 59405 / 9801 * D.z) / 18 + spread D.x / 50 := by
  simp only [Comparison.H, Comparison.BStar, reductionTest, reductionParams, firstTest,
    TestCoeffs.L, TestCoeffs.A', TestCoeffs.T₀, TestCoeffs.b₂, TestCoeffs.h₀, TestCoeffs.α,
    TestCoeffs.C₁, TestCoeffs.Dc]
  ring

/-- The constant `F₀` of (E.11) for the reduced test (`main.tex` line 1692). -/
theorem reductionTest_F₀ :
    (reductionTest β σ C D).F₀
      = 339769 / 245025 + 89730137 / 48514950 * D.z - 27 / 440 / D.z := by
  simp only [Comparison.F₀, reductionTest, reductionParams, firstTest, TestCoeffs.α, TestCoeffs.C₁,
    TestCoeffs.Dc, TestCoeffs.δz, TestCoeffs.τ, TestCoeffs.Ds, TestCoeffs.L, TestCoeffs.A',
    TestCoeffs.b₂]
  ring

/-- The constant `F₁` of (E.11) for the reduced test (`main.tex` line 1692). -/
theorem reductionTest_F₁ : (reductionTest β σ C D).F₁ = 2.32125 + 1.06125 * D.z / 18 := by
  simp only [Comparison.F₁, reductionTest, reductionParams, firstTest, TestCoeffs.A', TestCoeffs.T₀,
    TestCoeffs.b₂, TestCoeffs.h₀]
  ring

/-- The coefficient `Q_2` of the comparison for the reduced test, with `H` left symbolic
(`main.tex` lines 1708–1718). -/
theorem reductionTest_Q₂ :
    (reductionTest β σ C D).Q₂ = 24 / 25 + 7861 / 440 * β - D.x 0 * β / 2
      - 10 * (reductionTest β σ C D).H + (486 / 125 - 187433 / 198000 * β) * D.θ := by
  simp only [Comparison.Q₂, Comparison.G, Comparison.JStar, Comparison.L₀, Comparison.Dm,
    Comparison.Wj, nuDegree, reductionTest, reductionParams, firstTest, TestCoeffs.T₀,
    TestCoeffs.b₂, TestCoeffs.h₀, TestCoeffs.A']
  ring

/-- The off-diagonal coefficient `A_j = .18 j² + 1.26 j - 11.16 - 45.15 β` of the comparison for the
reduced test (`main.tex` line 1721). -/
theorem reductionTest_A (j : ℕ) :
    (reductionTest β σ C D).A j = 0.18 * (j : ℝ) ^ 2 + 1.26 * j - 11.16 - 45.15 * β := by
  simp only [Comparison.A, Comparison.G, Comparison.L₀, Comparison.JStar, cDegree, reductionTest,
    reductionParams, firstTest, TestCoeffs.T₀, TestCoeffs.b₂, TestCoeffs.h₀, TestCoeffs.A']
  ring

/-- The coefficient `Q_4` of the comparison (`main.tex` line 1719), for any test. -/
theorem Q_four (K : Comparison) :
    K.Q 4 = 12 * K.H + 1.032 + (56 / 15 - 0.4 * spread K.D.x) * K.G + 7 / 15 * K.JStar
      + K.L₀ * (19.25 - 85 / 8 * K.D.x 0) := by
  simp only [Comparison.Q, Comparison.Wj, sphericalEigenvalue, nuDegree]
  push_cast
  ring

/-- The coefficient `Q_6` of the comparison (`main.tex` line 1719), for any test. -/
theorem Q_six (K : Comparison) :
    K.Q 6 = 42 * K.H + 1638 / 475 + (56 / 19 - 0.4 * spread K.D.x) * K.G + 7 / 19 * K.JStar
      + K.L₀ * (1115 / 76 - 85 / 8 * K.D.x 0) := by
  simp only [Comparison.Q, Comparison.Wj, sphericalEigenvalue, nuDegree]
  push_cast
  ring

/-- A lower bound for `Q_j` valid at every degree, for any test with `G, J_*, L₀ ≥ 0`
(`main.tex` lines 1719–1724). -/
theorem Q_ge (K : Comparison) (hG : 0 ≤ K.G) (hJ : 0 ≤ K.JStar) (hL : 0 ≤ K.L₀) (j : ℕ) :
    K.H * (sphericalEigenvalue 6 j - 24) + 0.03 * sphericalEigenvalue 6 j - 7.02
        - 0.4 * K.G * spread K.D.x - 85 / 8 * K.D.x 0 * K.L₀ ≤ K.Q j := by
  have hnu : (0 : ℝ) < nuDegree j := by simp only [nuDegree]; positivity
  have hrho1 : 2 * (j : ℝ) / (2 * (j : ℝ) + 7) ≤ 1 := by
    rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) j; linarith
  have hlam0 : (0 : ℝ) ≤ sphericalEigenvalue 6 j := by
    simp only [sphericalEigenvalue]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h12 : (0 : ℝ) ≤ 12.5 / nuDegree j := div_nonneg (by norm_num) hnu.le
  have hB : (0 : ℝ) ≤ 0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
      + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / nuDegree j) := by
    have h2 : (0 : ℝ) ≤ K.L₀ * (36.25 + 12.5 / nuDegree j) := mul_nonneg hL (by linarith)
    linarith
  have key : K.Q j = (K.H * (sphericalEigenvalue 6 j - 24) + 0.03 * sphericalEigenvalue 6 j - 7.02
        - 0.4 * K.G * spread K.D.x - 85 / 8 * K.D.x 0 * K.L₀)
      + (0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
          + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / nuDegree j))
        * (1 - 2 * (j : ℝ) / (2 * (j : ℝ) + 7))
      + 87.5 * K.L₀ / nuDegree j := by
    simp only [Comparison.Q, Comparison.Wj]; ring
  rw [key]
  have hrhoterm : (0 : ℝ) ≤ (0.4 * sphericalEigenvalue 6 j + 2.1
      - 0.13 * (sphericalEigenvalue 6 j - 24) + 8 * K.G + K.JStar
      + K.L₀ * (36.25 + 12.5 / nuDegree j)) * (1 - 2 * (j : ℝ) / (2 * (j : ℝ) + 7)) :=
    mul_nonneg hB (by rw [sub_nonneg]; exact hrho1)
  have hlast : (0 : ℝ) ≤ 87.5 * K.L₀ / nuDegree j :=
    div_nonneg (mul_nonneg (by norm_num) hL) hnu.le
  linarith

/-- An upper bound for `Q_j` valid at every degree `j ≥ 1`, for any test with `H, G, J_*, L₀, d, X`
nonnegative (`main.tex` lines 1719–1724). -/
theorem Q_le (K : Comparison) (hG : 0 ≤ K.G) (hJ : 0 ≤ K.JStar) (hL : 0 ≤ K.L₀) (hH : 0 ≤ K.H)
    (hd : 0 ≤ spread K.D.x) (hX : 0 ≤ K.D.x 0) {j : ℕ} (hj : 1 ≤ j) :
    K.Q j ≤ (K.H + 0.3 + 8 * K.G + K.JStar + 137 * K.L₀) * sphericalEigenvalue 6 j := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hnu : (0 : ℝ) < nuDegree j := by simp only [nuDegree]; positivity
  have hlam1 : (1 : ℝ) ≤ sphericalEigenvalue 6 j := by
    simp only [sphericalEigenvalue]; push_cast; nlinarith [hj1]
  have hrho0 : (0 : ℝ) ≤ 2 * (j : ℝ) / (2 * (j : ℝ) + 7) := by positivity
  have hnu1 : (1 : ℝ) ≤ nuDegree j := by
    simp only [nuDegree]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hnuub : 100 / nuDegree j ≤ 100 := by
    rw [div_le_iff₀ hnu]; nlinarith [hnu1]
  have h12 : (0 : ℝ) ≤ 12.5 / nuDegree j := div_nonneg (by norm_num) hnu.le
  have hB : (0 : ℝ) ≤ 0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
      + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / nuDegree j) := by
    have h2 : (0 : ℝ) ≤ K.L₀ * (36.25 + 12.5 / nuDegree j) := mul_nonneg hL (by linarith)
    linarith [hlam1]
  have key : K.Q j = (K.H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
        + K.G * (8 - 0.4 * spread K.D.x) + K.JStar
        + K.L₀ * (36.25 + 100 / nuDegree j - 85 * K.D.x 0 / 8))
      - (0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
          + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / nuDegree j))
        * (2 * (j : ℝ) / (2 * (j : ℝ) + 7)) := by
    simp only [Comparison.Q, Comparison.Wj]; ring
  rw [key]
  have hdrop : (0 : ℝ) ≤ (0.4 * sphericalEigenvalue 6 j + 2.1
      - 0.13 * (sphericalEigenvalue 6 j - 24) + 8 * K.G + K.JStar
      + K.L₀ * (36.25 + 12.5 / nuDegree j)) * (2 * (j : ℝ) / (2 * (j : ℝ) + 7)) :=
    mul_nonneg hB hrho0
  have hbracket : (0 : ℝ) ≤ 137 * sphericalEigenvalue 6 j - 36.25 - 100 / nuDegree j
      + 85 * K.D.x 0 / 8 := by nlinarith [hlam1, hnuub, hX]
  have hLbr : (0 : ℝ) ≤ K.L₀ * (137 * sphericalEigenvalue 6 j - 36.25 - 100 / nuDegree j
      + 85 * K.D.x 0 / 8) := mul_nonneg hL hbracket
  nlinarith [hdrop, hLbr, mul_nonneg hG (sub_nonneg.mpr hlam1), mul_nonneg hG hd,
    mul_nonneg hJ (sub_nonneg.mpr hlam1), hH, hlam1]

/-- The elementary consequences of (E.1) used in the reduction (`main.tex` lines 1680–1684,
1346–1374): positivity and bounds for `z`, `e_*`, `w`, the relations `t = z s`, `z - t = w t`,
`Z₀ = z R₀`, `m = d / z`, and `X < .2943 (6 (1 + w) + z)`. -/
theorem reduction_facts (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    0 < D.z ∧ D.z < 1.6 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.13 ∧ 0 ≤ D.w ∧ D.w ≤ 0.3525 * D.z
      ∧ 0 ≤ spread D.x ∧ 1 / D.s = 1 + D.w ∧ D.t = D.z * D.s ∧ D.t ≤ D.z
      ∧ D.z - D.t = D.w * D.t ∧ 0 < D.t ∧ D.t < 4 / 3 ∧ D.Z₀ = D.z * D.R₀
      ∧ D.m = spread D.x / D.z ∧ D.x 0 < 0.2943 * (6 * (1 + D.w) + D.z) := by
  have hz : 0 < D.z := hI.z_pos
  have hs : 0 < D.s := h.s_pos
  have ht : 0 < D.t := h.t_pos
  have hs1 : D.s ≤ 1 := by linarith [hI.s_add_B_le, h.B_nonneg]
  have he0 : 0 ≤ D.eStar := by
    simp only [SixScalars.eStar]; exact div_nonneg h.B_nonneg ht.le
  have hw0 : 0 ≤ D.w := by
    simp only [SixScalars.w]; exact div_nonneg (by linarith) hs.le
  have htzs : D.t = D.z * D.s := by
    simp only [SixScalars.z]; field_simp
  refine ⟨hz, hI.z_lt_of_Z₀_lt hI.Z₀_lt, he0, hI.eStar_lt, hw0, ?_, ?_, ?_, htzs, ?_, ?_, ht, ?_,
    ?_, rfl, ?_⟩
  · have hze : D.z * D.eStar ≤ 0.13 * D.z := by nlinarith [hI.eStar_lt, hz]
    linarith [h.w_le, hze]
  · simp only [spread]; positivity
  · simp only [SixScalars.w]; field_simp; ring
  · nlinarith [htzs, mul_nonneg hz.le (show (0 : ℝ) ≤ 1 - D.s by linarith)]
  · simp only [SixScalars.z, SixScalars.w]; field_simp
  · have h1B : (0 : ℝ) < 1 - D.B := by linarith [hI.s_add_B_le]
    have hr : (D.t + 6) / (1 - D.B) < 22 / 3 := by linarith [hI.r_lt]
    rw [div_lt_iff₀ h1B] at hr
    nlinarith [hr, h.B_nonneg]
  · simp only [SixScalars.Z₀, SixScalars.z, SixScalars.R₀, SixScalars.eStar]
    field_simp [hs.ne', ht.ne']
  · have heq : 6 * (1 + D.w) + D.z = (D.t + 6) / D.s := by
      simp only [SixScalars.w, SixScalars.z]; field_simp; ring
    rw [heq, ← mul_div_assoc, lt_div_iff₀ hs]
    nlinarith [hI.l_zero_lt]

/-- The lower bound for the mean of the reduced test (Step 2, `main.tex` lines 1719–1724):
`ℳ - κ t R₀ ≥ 43.17 β - 3.96 - (4/3) G d`. -/
theorem reductionTest_mean_ge (hβ : 0 < β) (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    43.17 * β - 3.96 - 4 / 3 * (0.36 + 1.06125 * β) * spread D.x
      ≤ (reductionTest β σ C D).meanCoeff - (reductionTest β σ C D).P.κ * D.t * D.R₀ := by
  obtain ⟨hz, -, he0, -, -, hwz, -, -, -, htz, hzt, ht, htlt, -, -, -⟩ := reduction_facts D h hI
  have hDp : (0 : ℝ) < 55 / 4 - 5 * D.t := by linarith [htlt]
  have hmc : (reductionTest β σ C D).meanCoeff = -24 * (reductionTest β σ C D).H - 3.96
      + 12.0075 * β + β * (3.1 * (19075 / 32 * (55 / 4 - 5 * D.t)⁻¹ - 18.75)
        - 15.015625 * (1 + 7 * D.w) + 1177225 / 256 * (D.z * D.eStar) * (55 / 4 - 5 * D.t)⁻¹) := by
    simp only [Comparison.meanCoeff, Comparison.G, Comparison.L₀, reductionTest, reductionParams,
      firstTest, TestCoeffs.T₀, TestCoeffs.b₂, TestCoeffs.h₀, TestCoeffs.A', TestCoeffs.Pc,
      TestCoeffs.C₁, TestCoeffs.Yc, TestCoeffs.Dp, TestCoeffs.Dc]
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [hmc, reductionTest_H]
  simp only [reductionTest, reductionParams, SixScalars.R₀]
  have hg_pos : (0 : ℝ) < (55 / 4 - 5 * D.t)⁻¹ := inv_pos.mpr hDp
  have hg_mul : (55 / 4 - 5 * D.t)⁻¹ * (55 / 4 - 5 * D.t) = 1 := inv_mul_cancel₀ hDp.ne'
  have h2 : (4 : ℝ) / 55 ≤ (55 / 4 - 5 * D.t)⁻¹ := by
    nlinarith [hg_mul, mul_nonneg hg_pos.le ht.le, ht]
  have hw411 : D.w ≤ 4 / 11 * D.z := by nlinarith [hwz, hz.le]
  have h1 : (4 : ℝ) / 55 * (1 + 4 / 11 * D.z) ≤ (55 / 4 - 5 * D.t)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hDp]
    nlinarith [hzt, mul_nonneg ht.le (show (0 : ℝ) ≤ 4 / 11 * D.z - D.w by linarith [hw411])]
  have hze : (0 : ℝ) ≤ D.z * D.eStar := mul_nonneg hz.le he0
  have hp1 : (0 : ℝ) ≤ β * ((55 / 4 - 5 * D.t)⁻¹ - 4 / 55 - 16 / 605 * D.z) :=
    mul_nonneg hβ.le (by nlinarith [h1])
  have hp2 : (0 : ℝ) ≤ β * (D.z * D.eStar * ((55 / 4 - 5 * D.t)⁻¹ - 4 / 55)) :=
    mul_nonneg hβ.le (mul_nonneg hze (by linarith [h2]))
  have hp3 : (0 : ℝ) ≤ β * ((1 + 6 * D.eStar) * (D.z - D.t)) :=
    mul_nonneg hβ.le (mul_nonneg (by linarith [he0]) (by linarith [htz]))
  have hp4 : (0 : ℝ) ≤ β * (D.z / 8 + 1.75 * (D.z * D.eStar) - D.w) :=
    mul_nonneg hβ.le (by linarith [h.w_le])
  have hp5 : (0 : ℝ) ≤ β * D.z := mul_nonneg hβ.le hz.le
  have hp6 : (0 : ℝ) ≤ β * (D.z * D.eStar) := mul_nonneg hβ.le hze
  nlinarith [hp1, hp2, hp3, hp4, hp5, hp6, hβ.le]

/-- The bound for the projection cost (Step 3, `main.tex` lines 1719–1724): if `(D_H - D₀)(1 - v)
≤ a` and `D_F - max(D₀, D_H) ≤ p`, then `𝒟 ≤ R₀ (a/(18 s) + .006675 p z)`. -/
theorem projectionCost_le {K : Comparison} (h : K.D.Coupled) (hz : 0 < K.D.z) (he0 : 0 ≤ K.D.eStar)
    (he : K.D.eStar ≤ 0.13) {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (h1 : (K.DH - K.D₀) * (1 - K.D.vStar) ≤ a) (h2 : K.DF - max K.D₀ K.DH ≤ p) :
    K.projectionCost ≤ K.D.R₀ * (a / (18 * K.D.s) + 0.006675 * p * K.D.z) := by
  have hs : 0 < K.D.s := h.s_pos
  have ht : 0 < K.D.t := h.t_pos
  have hv1 : (0 : ℝ) ≤ 1 - K.D.vStar := by linarith [h.v_le]
  have hR0 : 0 < K.D.R₀ := by simp only [SixScalars.R₀]; linarith [he0]
  have hR0ub : K.D.R₀ ≤ 1.78 := by simp only [SixScalars.R₀]; linarith [he]
  have hZ0 : K.D.Z₀ = K.D.z * K.D.R₀ := by
    simp only [SixScalars.Z₀, SixScalars.z, SixScalars.R₀, SixScalars.eStar]
    field_simp [hs.ne', ht.ne']
  have hvv : K.D.vStar * (1 - K.D.vStar) ≤ 1 / 4 := by nlinarith [sq_nonneg (K.D.vStar - 1 / 2)]
  have h18s : (0 : ℝ) < 18 * K.D.s := mul_pos (by norm_num) hs
  have hnum : max 0 (K.DH - K.D₀) * (1 - K.D.vStar) ≤ a := by
    rw [max_mul_of_nonneg 0 (K.DH - K.D₀) hv1, zero_mul]; exact max_le ha h1
  have hpartA : max 0 (K.DH - K.D₀) / (18 * K.D.s) * (1 - K.D.vStar) ≤ a / (18 * K.D.s) := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hnum h18s.le
  have hMp : max 0 (K.DF - max K.D₀ K.DH) ≤ p := max_le hp h2
  have hvv0 : (0 : ℝ) ≤ K.D.vStar * (1 - K.D.vStar) := mul_nonneg h.v_nonneg hv1
  have hfactor : max 0 (K.DF - max K.D₀ K.DH) * (K.D.R₀ * (K.D.vStar * (1 - K.D.vStar)))
      ≤ p * (1.78 * (1 / 4)) := by
    apply mul_le_mul hMp _ (mul_nonneg hR0.le hvv0) hp
    exact mul_le_mul hR0ub hvv hvv0 (by norm_num)
  have hpartB : 0.015 * max 0 (K.DF - max K.D₀ K.DH) * (K.D.z * K.D.R₀) * K.D.vStar
      * (1 - K.D.vStar) ≤ 0.006675 * p * K.D.z := by
    calc 0.015 * max 0 (K.DF - max K.D₀ K.DH) * (K.D.z * K.D.R₀) * K.D.vStar * (1 - K.D.vStar)
        = 0.015 * K.D.z
            * (max 0 (K.DF - max K.D₀ K.DH) * (K.D.R₀ * (K.D.vStar * (1 - K.D.vStar)))) := by ring
      _ ≤ 0.015 * K.D.z * (p * (1.78 * (1 / 4))) :=
          mul_le_mul_of_nonneg_left hfactor (mul_nonneg (by norm_num) hz.le)
      _ = 0.006675 * p * K.D.z := by ring
  simp only [Comparison.projectionCost, hZ0]
  apply mul_le_mul_of_nonneg_left _ hR0.le
  exact add_le_add hpartA hpartB

end HarmonicMap
