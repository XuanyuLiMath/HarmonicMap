module

public import P2.DefsStressCore

/-!
# Scalar constants and bounds for the eight-column test with a diagonal correction (II.5)

`main.tex` lines 1987–2288. The constants of the test `stressTest x` (C1), the closed forms of the
coefficients `G`, `H`, `L₀`, `J_*`, `L_c`, `W`, `D_H`, `D_-`, `A_f`, `F₀`, `F₁` of the core
inequality for `stressCore β D` (C2), the scalar bounds (E.1), (E.13) collected for this chapter
(C3), and the numeric ranges of `G`, `H` for the two rows (C4). The two final real inequalities of
the chapter, the row-one exclusion (K3) and the row-two conclusion (K4), close §2.3.
-/

@[expose] public section

namespace HarmonicMap

/-- **C1** (`main.tex` lines 1987–2288): the constants of the eight-column test `stressTest x`. They
depend only on `r = 7`, `a = .56`, `b = .44`, `c = 1.55`, `k_Z = 79/42`, not on `x`. -/
theorem stressTest_consts (x : Fin 7 → ℝ) :
    (stressTest x).Dc = 13.75 ∧ (stressTest x).Pc = 43.75 ∧ (stressTest x).Yc = 37.5
    ∧ (stressTest x).C₁ = 13.64 ∧ (stressTest x).b₂ = 0.4356 ∧ (stressTest x).A' = 0.37632
    ∧ (stressTest x).h₀ = 0.130368 ∧ (stressTest x).T₀ = 0.958632 ∧ (stressTest x).L = 24.868
    ∧ (stressTest x).τ = 4 / 11 ∧ (stressTest x).δz = 61 / 198 ∧ (stressTest x).α = 4.92032
    ∧ (stressTest x).Ds = 0.04752 ∧ (stressTest x).Tf = 107.9225 ∧ (stressTest x).K₁ = 7.91
    ∧ (stressTest x).KZ = 31.375 ∧ (stressTest x).ρ = 2607 / 1400
    ∧ ∀ t : ℝ, (stressTest x).Dp t = 13.75 - 5 * t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro t; norm_num [TestCoeffs.Dp, TestCoeffs.Dc, stressTest])
    | norm_num [TestCoeffs.Dc, TestCoeffs.Pc, TestCoeffs.Yc, TestCoeffs.C₁, TestCoeffs.b₂,
        TestCoeffs.A', TestCoeffs.h₀, TestCoeffs.T₀, TestCoeffs.L, TestCoeffs.τ, TestCoeffs.δz,
        TestCoeffs.α, TestCoeffs.Ds, TestCoeffs.Tf, TestCoeffs.K₁, TestCoeffs.KZ, TestCoeffs.ρ,
        TestCoeffs.Dc, stressTest]

/-- **C2** (`main.tex` lines 1987–2288): the closed forms of the coefficients of the core inequality
for `stressCore β D`, in terms of `β`, `z`, `w`, `d = spread x` and `η = .08 min(x₇, .16)`. -/
theorem stressCore_fields (β : ℝ) (D : SixHarmonics) :
    (stressCore β D).G = 0.36 + β * (0.958632 - 2607 / 280 * (0.08 * min (D.x 6) 0.16))
    ∧ (stressCore β D).H =
        β * ((24.868 + 0.301056 * D.z + 1.806336 * (D.w + D.z / 18) + 0.958632 * spread D.x) / 18
          + 4.92032 * (D.z / 18)) + 0.36 * spread D.x / 18
    ∧ (stressCore β D).L₀ = 0.37632 * β
    ∧ (stressCore β D).JStar = 2.346624 * β
    ∧ (stressCore β D).Lc = 65.1 * β
    ∧ (stressCore β D).W = 19.7568 * β + 16 * (stressCore β D).G + 5.4
    ∧ (stressCore β D).DH = 12.225024 * β
    ∧ (stressCore β D).Dm = 7.58976 * β
    ∧ (stressCore β D).Af = 39.58005 * β
    ∧ (stressCore β D).F₀ = 1927247 / 1125000 + 2310344 / 1546875 * D.z - 0.04752 / D.z
    ∧ (stressCore β D).F₁ = 2.539176 + 0.958632 * (D.z / 18) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Core.G, stressCore, stressParams, stressTest, TestCoeffs.T₀, TestCoeffs.b₂,
      TestCoeffs.h₀, TestCoeffs.ρ]; ring
  · simp only [Core.H, stressCore, stressParams, stressTest, TestCoeffs.L, TestCoeffs.A',
      TestCoeffs.T₀, TestCoeffs.b₂, TestCoeffs.h₀, TestCoeffs.α, TestCoeffs.C₁, TestCoeffs.Dc]; ring
  · simp only [Core.L₀, stressCore, stressParams, stressTest, TestCoeffs.A']; ring
  · simp only [Core.JStar, stressCore, stressParams, stressTest, TestCoeffs.h₀]; ring
  · simp only [Core.Lc, stressCore, stressParams, stressTest, TestCoeffs.Yc]; ring
  · simp only [Core.W, Core.L₀, stressCore, stressParams, stressTest, TestCoeffs.A']; ring
  · simp only [Core.DH, Core.L₀, Core.JStar, stressCore, stressParams, stressTest, TestCoeffs.A',
      TestCoeffs.h₀]; ring
  · simp only [Core.Dm, Core.L₀, Core.JStar, stressCore, stressParams, stressTest, TestCoeffs.A',
      TestCoeffs.h₀]; ring
  · simp only [Core.Af, Core.L₀, stressCore, stressParams, stressTest, TestCoeffs.A', TestCoeffs.Tf,
      TestCoeffs.Pc, TestCoeffs.Yc]; ring
  · simp only [Core.F₀, stressCore, stressParams, stressTest, TestCoeffs.α, TestCoeffs.C₁,
      TestCoeffs.Dc, TestCoeffs.Ds, TestCoeffs.L, TestCoeffs.A', TestCoeffs.b₂]; ring
  · simp only [Core.F₁, stressCore, stressParams, stressTest, TestCoeffs.A', TestCoeffs.T₀,
      TestCoeffs.b₂, TestCoeffs.h₀]; ring

/-- **C3** (`main.tex` lines 1923–1926): the scalar bounds of chapters II.1 and II.4 collected for
II.5, with the energy gap `8 (1 - B - s) ≤ t + 6 B` of `energy_splitting` (`main.tex` line 904). -/
theorem stress_scalar_bounds {D : SixHarmonics} (h1 : D.toSixScalars.InitialBounds)
    (h13 : D.toSixScalars.ReducedBounds) (hgap : 8 * (1 - D.B - D.s) ≤ D.t + 6 * D.B) :
    0 < D.z ∧ D.z < 0.32 ∧ 0.9557 ≤ D.s ∧ D.s ≤ 1 ∧ 0 ≤ D.eStar ∧ 0 ≤ D.z * D.eStar
      ∧ D.z * D.eStar ≤ 0.0036 ∧ D.z * D.eStar = D.B / D.s ∧ 0 ≤ D.w
      ∧ D.w ≤ D.z / 8 + 1.75 * (D.z * D.eStar) ∧ 0.9557 * D.z ≤ D.t ∧ D.t ≤ D.z
      ∧ D.t + 6 * D.B ≤ 0.3416 ∧ D.t * D.eStar = D.B ∧ D.B ≤ D.z * D.eStar
      ∧ 0 ≤ spread D.x ∧ spread D.x < 0.20 ∧ D.Z₀ = D.z + 6 * (D.z * D.eStar)
      ∧ spread D.x = D.z * D.m ∧ 0 ≤ D.m := by
  have hs0 : 0 < D.s := lt_trans (by norm_num) h1.s_gt
  have ht0 : 0 < D.t := h1.t_pos
  have hz0 : 0 < D.z := div_pos ht0 hs0
  have hsle : D.s ≤ 1 := by have := h1.B_nonneg; have := h1.s_add_B_le; linarith
  have hwlt : (1 - D.s) / D.s < 0.0463 := h13.w_lt
  have hwlt' : 1 - D.s < 0.0463 * D.s := by rw [div_lt_iff₀ hs0] at hwlt; linarith
  have hs9557 : 0.9557 ≤ D.s := by linarith
  have heStar0 : 0 ≤ D.eStar := div_nonneg h1.B_nonneg ht0.le
  have htz : D.t = D.z * D.s := by rw [SixScalars.z]; field_simp
  have hteB : D.t * D.eStar = D.B := by rw [SixScalars.eStar]; field_simp
  have e1 : D.z * D.s = D.t := htz.symm
  have e2 : D.z * D.eStar * D.s = D.B := by rw [mul_right_comm, e1, hteB]
  have hze_eq : D.z * D.eStar = D.B / D.s := by rw [eq_div_iff hs0.ne', e2]
  have hzeB : D.B / D.s < 0.0036 := h13.mean_lt
  have hze_le : D.z * D.eStar ≤ 0.0036 := by rw [hze_eq]; linarith
  have hze0 : 0 ≤ D.z * D.eStar := mul_nonneg hz0.le heStar0
  have hw0 : 0 ≤ D.w := div_nonneg (by linarith) hs0.le
  have hwgap : D.w ≤ D.z / 8 + 1.75 * (D.z * D.eStar) := by
    have key : (D.z / 8 + 1.75 * (D.z * D.eStar)) * D.s = D.t / 8 + 1.75 * D.B := by
      linear_combination (1 / 8 : ℝ) * e1 + 1.75 * e2
    rw [SixScalars.w, div_le_iff₀ hs0, key]; linarith
  have htle : D.t ≤ D.z := by rw [htz]; nlinarith [hz0.le, hsle, hs0]
  have h9557z : 0.9557 * D.z ≤ D.t := by rw [htz]; nlinarith [hz0.le, hs9557]
  have hzlt : D.z < 0.32 := h13.z_lt
  have hBze : D.B ≤ D.z * D.eStar := by rw [← hteB]; exact mul_le_mul_of_nonneg_right htle heStar0
  have htB : D.t + 6 * D.B ≤ 0.3416 := by linarith
  have hspread0 : 0 ≤ spread D.x :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hspreadlt : spread D.x < 0.20 := h13.spread_lt
  have hZ0 : D.Z₀ = D.z + 6 * (D.z * D.eStar) := by
    rw [SixScalars.Z₀, div_eq_iff hs0.ne']; linear_combination -e1 - 6 * e2
  have hdm : spread D.x = D.z * D.m := by rw [SixScalars.m]; field_simp
  have hm0 : 0 ≤ D.m := div_nonneg hspread0 hz0.le
  exact ⟨hz0, hzlt, hs9557, hsle, heStar0, hze0, hze_le, hze_eq, hw0, hwgap, h9557z, htle, htB,
    hteB, hBze, hspread0, hspreadlt, hZ0, hdm, hm0⟩

/-- **C4** (`main.tex` lines 1987–2288): the ranges of `G` and `H` for the two rows, `β = .28`
(with `d ≤ .20`) and `β = .39` (with `d ≤ .1176`). -/
theorem stress_G_H_bounds {D : SixHarmonics} (h1 : D.toSixScalars.InitialBounds)
    (h13 : D.toSixScalars.ReducedBounds) (hgap : 8 * (1 - D.B - D.s) ≤ D.t + 6 * D.B) :
    (0.595 ≤ (stressCore 0.28 D).G ∧ (stressCore 0.28 D).G ≤ 0.6285
      ∧ 0.3868 ≤ (stressCore 0.28 D).H ∧ (stressCore 0.28 D).H ≤ 0.422)
    ∧ (spread D.x ≤ 0.1176 →
      0.6873 ≤ (stressCore 0.39 D).G ∧ (stressCore 0.39 D).G ≤ 0.7339
        ∧ 0.5388 ≤ (stressCore 0.39 D).H ∧ (stressCore 0.39 D).H ≤ 0.583) := by
  obtain ⟨hz0, hzlt, -, -, -, -, -, -, hw0, -, -, -, -, -, -, hd0, hdlt, -, -, -⟩ :=
    stress_scalar_bounds h1 h13 hgap
  have hwub : D.w < 0.0463 := h13.w_lt
  have hmin0 : 0 ≤ min (D.x 6) 0.16 := le_min (h1.x_nonneg 6) (by norm_num)
  have hmin16 : min (D.x 6) 0.16 ≤ 0.16 := min_le_right _ _
  obtain ⟨hG1, hH1, -⟩ := stressCore_fields 0.28 D
  obtain ⟨hG2, hH2, -⟩ := stressCore_fields 0.39 D
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hd1176 => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hG1]; linarith
  · rw [hG1]; linarith
  · rw [hH1]; nlinarith [hz0.le, hw0, hd0, hzlt, hwub, hdlt]
  · rw [hH1]; nlinarith [hz0.le, hw0, hd0, hzlt, hwub, hdlt]
  · rw [hG2]; linarith
  · rw [hG2]; linarith
  · rw [hH2]; nlinarith [hz0.le, hw0, hd0, hzlt, hwub, hd1176]
  · rw [hH2]; nlinarith [hz0.le, hw0, hd0, hzlt, hwub, hd1176]

end HarmonicMap
