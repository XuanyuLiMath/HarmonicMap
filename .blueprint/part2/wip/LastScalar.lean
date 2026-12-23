module

public import P2.DefsLastRows

/-!
# The scalar inequalities of the two final tests of II.D

`main.tex` lines 3728–4177 (II.D). This file collects the real-number facts behind the two
inequalities (E.25a) and (E.25b): the values of the constants of the core inequality for the test
`sevenTest τ x` (`sevenTest_*`, `LastRow.core_*`), the bounds on the coefficients `H`, `ℳ`, the
projection cost and the variance, the degree-two and higher-degree sign conditions, two abstract
summation lemmas, and the two final collections.

All constants are exact consequences of the identities of the paper; see `main.tex` lines 3737–3743
for the table.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {τ : ℝ} {x : Fin 7 → ℝ}

/-! ### The constants of the test `sevenTest τ x` -/

/-- `a = .6`. -/
theorem sevenTest_a : (sevenTest τ x).a = 0.6 := by norm_num [sevenTest]

/-- `b = .4`. -/
theorem sevenTest_b : (sevenTest τ x).b = 0.4 := by norm_num [sevenTest]

/-- `A' = .36`. -/
theorem sevenTest_A' : (sevenTest τ x).A' = 0.36 := by
  simp only [TestCoeffs.A', sevenTest]; norm_num

/-- `h₀ = .144`. -/
theorem sevenTest_h₀ : (sevenTest τ x).h₀ = 0.144 := by
  simp only [TestCoeffs.h₀, sevenTest]; norm_num

/-- `b₂ = .36`. -/
theorem sevenTest_b₂ : (sevenTest τ x).b₂ = 0.36 := by
  simp only [TestCoeffs.b₂, sevenTest]; norm_num

/-- `T₀ = .756`. -/
theorem sevenTest_T₀ : (sevenTest τ x).T₀ = 0.756 := by
  simp only [TestCoeffs.T₀, TestCoeffs.b₂, TestCoeffs.h₀, sevenTest]; norm_num

/-- `L = 24.3`. -/
theorem sevenTest_L : (sevenTest τ x).L = 24.3 := by
  simp only [TestCoeffs.L, TestCoeffs.A', sevenTest]; norm_num

/-- `τ = 8/27` (the `TestCoeffs.τ`, not the argument of `sevenTest`). -/
theorem sevenTest_τ : (sevenTest τ x).τ = 8 / 27 := by
  simp only [TestCoeffs.τ, TestCoeffs.Dc, sevenTest]; norm_num

/-- `δ_z = 13/54`. -/
theorem sevenTest_δz : (sevenTest τ x).δz = 13 / 54 := by
  simp only [TestCoeffs.δz, TestCoeffs.τ, TestCoeffs.Dc, sevenTest]; norm_num

/-- `α = 4`. -/
theorem sevenTest_α : (sevenTest τ x).α = 4 := by
  simp only [TestCoeffs.α, TestCoeffs.C₁, TestCoeffs.Dc, sevenTest]; norm_num

/-- `D_s = 0`. -/
theorem sevenTest_Ds : (sevenTest τ x).Ds = 0 := by
  simp only [TestCoeffs.Ds, TestCoeffs.Dc, sevenTest]; norm_num

/-- `T_f = 93.825`. -/
theorem sevenTest_Tf : (sevenTest τ x).Tf = 93.825 := by
  simp only [TestCoeffs.Tf, TestCoeffs.Pc, sevenTest]; norm_num

/-- `K₁ = 8.4`. -/
theorem sevenTest_K₁ : (sevenTest τ x).K₁ = 8.4 := by
  simp only [TestCoeffs.K₁, sevenTest]; norm_num

/-- `ρ = 1.4`. -/
theorem sevenTest_ρ : (sevenTest τ x).ρ = 1.4 := by
  simp only [TestCoeffs.ρ, sevenTest]; norm_num

/-- `K_Z = 28`. -/
theorem sevenTest_KZ : (sevenTest τ x).KZ = 28 := by
  simp only [TestCoeffs.KZ, sevenTest]; norm_num

/-- `P_c = 37.5`. -/
theorem sevenTest_Pc : (sevenTest τ x).Pc = 37.5 := by
  simp only [TestCoeffs.Pc, sevenTest]; norm_num

/-- `Y_c = 31.25`. -/
theorem sevenTest_Yc : (sevenTest τ x).Yc = 31.25 := by
  simp only [TestCoeffs.Yc, sevenTest]; norm_num

/-- `C₁ = 13.5`. -/
theorem sevenTest_C₁ : (sevenTest τ x).C₁ = 13.5 := by
  simp only [TestCoeffs.C₁, sevenTest]; norm_num

/-- `D_c = 13.5`. -/
theorem sevenTest_Dc : (sevenTest τ x).Dc = 13.5 := by
  simp only [TestCoeffs.Dc, sevenTest]; norm_num

/-- `D_p t = 13.5 - 4 t`. -/
theorem sevenTest_Dp (t : ℝ) : (sevenTest τ x).Dp t = 13.5 - 4 * t := by
  simp only [TestCoeffs.Dp, TestCoeffs.Dc, sevenTest]; ring

/-- `T = correctionMass τ x`. -/
theorem sevenTest_correction : (sevenTest τ x).correction x = correctionMass τ x := rfl

/-! ### The constants of the core inequality for a row -/

variable (R : LastRow) (D : SixHarmonics)

/-- `G = .36 + β (.756 - 7 τ)`. -/
theorem LastRow.core_G : (R.core x D).G = 0.36 + R.β * (0.756 - 7 * R.τ) := by
  simp only [LastRow.core, Core.G, LastRow.params, sevenTest_T₀, sevenTest_ρ]; ring

/-- `L₀ = .36 β`. -/
theorem LastRow.core_L₀ : (R.core x D).L₀ = 0.36 * R.β := by
  simp only [LastRow.core, Core.L₀, LastRow.params, sevenTest_A']; ring

/-- `J_* = 2.592 β`. -/
theorem LastRow.core_JStar : (R.core x D).JStar = 2.592 * R.β := by
  simp only [LastRow.core, Core.JStar, LastRow.params, sevenTest_h₀]; ring

/-- `L_c = 58.125 β`. -/
theorem LastRow.core_Lc : (R.core x D).Lc = 58.125 * R.β := by
  simp only [LastRow.core, Core.Lc, LastRow.params, TestCoeffs.Yc, sevenTest]
  ring

/-- `W = 18.9 β + 16 G + 5.4`. -/
theorem LastRow.core_W : (R.core x D).W = 18.9 * R.β + 16 * (R.core x D).G + 5.4 := by
  rw [Core.W, LastRow.core_L₀]; ring

/-- `D_H = 12.042 β`. -/
theorem LastRow.core_DH : (R.core x D).DH = 12.042 * R.β := by
  rw [Core.DH, LastRow.core_L₀, LastRow.core_JStar]; ring

/-- `D_- = 52.56 β / 7`. -/
theorem LastRow.core_Dm : (R.core x D).Dm = 52.56 * R.β / 7 := by
  rw [Core.Dm, LastRow.core_L₀, LastRow.core_JStar]; ring

/-- `A_f = 41.721875 β - D_-'`. -/
theorem LastRow.core_Af : (R.core x D).Af = 41.721875 * R.β - R.Dm' := by
  simp only [LastRow.core, Core.Af, Core.L₀, LastRow.params, TestCoeffs.Tf, TestCoeffs.Pc,
    TestCoeffs.Yc, TestCoeffs.A', sevenTest]
  ring

/-- `F₀ = 4 ρ₀ - 2.898 - (.576 / 27) z`, with `ρ₀ = 1 / (1 - (13/54) z)`. -/
theorem LastRow.core_F₀ :
    (R.core x D).F₀ = 4 * (1 / (1 - 13 / 54 * D.z)) - 2.898 - 0.576 / 27 * D.z := by
  simp only [LastRow.core, Core.F₀, LastRow.params, sevenTest_α, sevenTest_Ds, sevenTest_L,
    sevenTest_b₂, sevenTest_A']
  ring

/-- `F₁ = 2.268 + .042 z`. -/
theorem LastRow.core_F₁ : (R.core x D).F₁ = 2.268 + 0.042 * D.z := by
  simp only [LastRow.core, Core.F₁, LastRow.params, sevenTest_A', sevenTest_T₀]; ring

/-- `H = β ((24.3 + .288 z + 1.728 (w + z/18) + .756 d)/18 + 4 ρ₁) + .02 d`,
with `ρ₁ = t / (1 - (8/27) t) / (18 (1 - (13/54) z))`. -/
theorem LastRow.core_H :
    (R.core x D).H = R.β * ((24.3 + 0.288 * D.z + 1.728 * (D.w + D.z / 18)
        + 0.756 * spread D.x) / 18
      + 4 * (D.t / (1 - 8 / 27 * D.t) / (18 * (1 - 13 / 54 * D.z)))) + 0.02 * spread D.x := by
  simp only [LastRow.core, Core.H, LastRow.params, sevenTest_L, sevenTest_A', sevenTest_T₀,
    sevenTest_α]
  ring

end HarmonicMap
