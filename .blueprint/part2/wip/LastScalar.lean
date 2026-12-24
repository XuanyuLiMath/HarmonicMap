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


/-! ### S1: bounds on the correction mass (main.tex lines 3755-3769) -/

section S1
variable {x : Fin 7 → ℝ}

variable {x : Fin 7 → ℝ}

/-- `∑ i, (A + B (x_i - 1) + C (x_i - 1)²) = 7 A + B ∑(x_i - 1) + C ∑(x_i - 1)²`. -/
theorem sum_affine_quadratic (A B C : ℝ) :
    ∑ i : Fin 7, (A + B * (x i - 1) + C * (x i - 1) ^ 2)
      = 7 * A + B * (∑ i, (x i - 1)) + C * (∑ i, (x i - 1) ^ 2) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum, ← Finset.mul_sum, nsmul_eq_mul]
  push_cast; ring

/-- A uniform bound for `∑ x_i (τ (1/x_i - 1))²` by a tangent parabola in `x_i`, for `κ b₀ y² = 1`. -/
theorem correctionMass_le_of {b₀ y κ τ dm Tm : ℝ}
    (hx : ∀ i, b₀ ≤ x i) (hb₀ : 0 < b₀) (hκ : 0 ≤ κ) (hκby : κ * b₀ * y ^ 2 = 1)
    (h7 : ∑ i, x i = 7) (hd : spread x ≤ dm)
    (hfin : τ ^ 2 * (7 * (κ * (1 - b₀) * (1 - y) ^ 2) + 7 * κ * dm) ≤ Tm) :
    correctionMass τ x ≤ Tm := by
  have hxpos : ∀ i, 0 < x i := fun i => lt_of_lt_of_le hb₀ (hx i)
  have hrw : correctionMass τ x = τ ^ 2 * ∑ i, (1 - x i) ^ 2 / x i := by
    rw [correctionMass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      have hi : x i ≠ 0 := (hxpos i).ne'; field_simp
  have hs1 : ∑ i : Fin 7, (x i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, h7, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hs2 : ∑ i : Fin 7, (x i - 1) ^ 2 = 7 * spread x := by rw [spread]; ring
  have hterm : ∑ i, (1 - x i) ^ 2 / x i
      ≤ 7 * (κ * (1 - b₀) * (1 - y) ^ 2) + 7 * κ * spread x := by
    have hle : ∑ i, (1 - x i) ^ 2 / x i
        ≤ ∑ i : Fin 7, (κ * (1 - b₀) * (1 - y) ^ 2
          + (1 + κ * (2 - b₀ - 2 * y)) * (x i - 1) + κ * (x i - 1) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_le_iff₀ (hxpos i)]
      have hid : (κ * (1 - b₀) * (1 - y) ^ 2 + (1 + κ * (2 - b₀ - 2 * y)) * (x i - 1)
          + κ * (x i - 1) ^ 2) * x i - (1 - x i) ^ 2
          = κ * (x i - b₀) * (x i - y) ^ 2 + (1 - x i) * (κ * b₀ * y ^ 2 - 1) := by ring
      have hnn : 0 ≤ κ * (x i - b₀) * (x i - y) ^ 2 :=
        mul_nonneg (mul_nonneg hκ (by linarith [hx i])) (sq_nonneg _)
      have hz : (1 - x i) * (κ * b₀ * y ^ 2 - 1) = 0 := by rw [hκby]; ring
      linarith [hid, hnn, hz]
    refine hle.trans (le_of_eq ?_)
    rw [sum_affine_quadratic, hs1, hs2]; ring
  have hτ2 : (0:ℝ) ≤ τ ^ 2 := sq_nonneg _
  calc correctionMass τ x = τ ^ 2 * ∑ i, (1 - x i) ^ 2 / x i := hrw
    _ ≤ τ ^ 2 * (7 * (κ * (1 - b₀) * (1 - y) ^ 2) + 7 * κ * spread x) :=
        mul_le_mul_of_nonneg_left hterm hτ2
    _ ≤ τ ^ 2 * (7 * (κ * (1 - b₀) * (1 - y) ^ 2) + 7 * κ * dm) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 7 * κ)]) hτ2
    _ ≤ Tm := hfin

/-- Row I: `correctionMass .030 x ≤ .00407` for `x_i ≥ .16`, `∑ x = 7`, `d ≤ .1176`. -/
theorem correctionMass_le_I (hx : ∀ i, 0.16 ≤ x i) (h7 : ∑ i, x i = 7)
    (hd : spread x ≤ 0.1176) : correctionMass 0.030 x ≤ 0.00407 :=
  correctionMass_le_of (b₀ := 0.16) (y := 57/50) (κ := 15625/3249) hx (by norm_num) (by norm_num)
    (by norm_num) h7 hd (by norm_num)

/-- Row II: `correctionMass .0475 x ≤ .0037` for `x_i ≥ .307`, `∑ x = 7`, `d ≤ .08`. -/
theorem correctionMass_le_II (hx : ∀ i, 0.307 ≤ x i) (h7 : ∑ i, x i = 7)
    (hd : spread x ≤ 0.08) : correctionMass 0.0475 x ≤ 0.0037 :=
  correctionMass_le_of (b₀ := 0.307) (y := 28/25) (κ := 78125/30086) hx (by norm_num) (by norm_num)
    (by norm_num) h7 hd (by norm_num)

end S1

/-! ### S3: bounds on the coefficient H and the slope of the reciprocal -/

section S3
variable {x : Fin 7 → ℝ} {R : LastRow} {D : SixHarmonics}

variable {x : Fin 7 → ℝ} {R : LastRow} {D : SixHarmonics}

/-- `ρ₁ ≥ 0` in the range of a row. -/
theorem LastRow.params_ρ₁_nonneg (h : R.Region D) : 0 ≤ (R.params D).ρ₁ := by
  simp only [LastRow.params]
  have hd1 : (0:ℝ) < 1 - 8 / 27 * D.t := by nlinarith [h.t_le, h.z_le]
  have hd2 : (0:ℝ) < 1 - 13 / 54 * D.z := by nlinarith [h.z_le]
  exact div_nonneg (div_nonneg h.t_pos.le hd1.le) (by positivity)

/-- `ρ₁ ≤ .00971` in the range of a row. -/
theorem LastRow.params_ρ₁_le (h : R.Region D) : (R.params D).ρ₁ ≤ 0.00971 := by
  simp only [LastRow.params]
  have ht : D.t ≤ 0.16 := le_trans h.t_le h.z_le
  have hd1 : (0:ℝ) < 1 - 8 / 27 * D.t := by nlinarith [h.t_le, h.z_le]
  have hN : D.t / (1 - 8 / 27 * D.t) ≤ 0.168 := by
    rw [div_le_iff₀ hd1]; nlinarith [ht, h.t_pos]
  have hNnn : 0 ≤ D.t / (1 - 8 / 27 * D.t) := div_nonneg h.t_pos.le hd1.le
  have hM : (17.3052:ℝ) ≤ 18 * (1 - 13 / 54 * D.z) := by nlinarith [h.z_le]
  rw [div_le_iff₀ (by linarith [hM] : (0:ℝ) < 18 * (1 - 13 / 54 * D.z))]
  calc D.t / (1 - 8 / 27 * D.t) ≤ 0.168 := hN
    _ ≤ 0.00971 * 17.3052 := by norm_num
    _ ≤ 0.00971 * (18 * (1 - 13 / 54 * D.z)) := by nlinarith [hM]

/-- `H ≥ 1.35 β`. -/
theorem LastRow.core_H_ge (hR : R = rowI ∨ R = rowII) (h : R.Region D) :
    1.35 * R.β ≤ (R.core x D).H := by
  rw [LastRow.core_H]
  have hβ : 0 ≤ R.β := by rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
  have hd : 0 ≤ spread D.x := by rw [spread]; positivity
  have hρ := R.params_ρ₁_nonneg h
  simp only [LastRow.params] at hρ
  have hbr : 1.35 ≤ (24.3 + 0.288 * D.z + 1.728 * (D.w + D.z / 18) + 0.756 * spread D.x) / 18 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [h.z_pos, h.w_nonneg, hd]
  nlinarith [mul_le_mul_of_nonneg_left (by linarith [hbr, hρ] :
      (1.35:ℝ) ≤ (24.3 + 0.288 * D.z + 1.728 * (D.w + D.z / 18) + 0.756 * spread D.x) / 18
        + 4 * (D.t / (1 - 8 / 27 * D.t) / (18 * (1 - 13 / 54 * D.z)))) hβ, hd]

/-- `H ≤ .599` (row I). -/
theorem LastRow.core_H_le_I (h : rowI.Region D) : (rowI.core x D).H ≤ 0.599 := by
  rw [LastRow.core_H]
  have hρ := rowI.params_ρ₁_le h
  simp only [LastRow.params] at hρ
  have hd : 0 ≤ spread D.x := by rw [spread]; positivity
  have hdm := h.spread_le
  simp only [rowI] at hdm ⊢
  nlinarith [h.z_pos, h.z_le, h.w_nonneg, h.w_le, hd, hdm, hρ]

/-- `H ≤ .674` (row II). -/
theorem LastRow.core_H_le_II (h : rowII.Region D) : (rowII.core x D).H ≤ 0.674 := by
  rw [LastRow.core_H]
  have hρ := rowII.params_ρ₁_le h
  simp only [LastRow.params] at hρ
  have hd : 0 ≤ spread D.x := by rw [spread]; positivity
  have hdm := h.spread_le
  simp only [rowII] at hdm ⊢
  nlinarith [h.z_pos, h.z_le, h.w_nonneg, h.w_le, hd, hdm, hρ]

/-- `0 ≤ H - .10 - .13 (x₀ - 1)`. -/
theorem LastRow.core_H_sub_nonneg (hR : R = rowI ∨ R = rowII) (h : R.Region D) :
    0 ≤ (R.core x D).H - 0.10 - 0.13 * (D.x 0 - 1) := by
  have hge := R.core_H_ge (x := x) hR h
  have hx0 := h.le_hi 0
  rcases hR with rfl | rfl <;>
  · simp only [rowI, rowII] at hge hx0 ⊢
    linarith [hge, hx0]

end S3

/-! ### S10: abstract pairing and telescoping-absorption lemmas -/

section S10

/-- A pairing bound: if `N² ≤ L q q'` and `A² L ≤ 4 u v`, then `-(u q + v q') ≤ A N`. -/
theorem pairing_ge {A N q q' u v L : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hN : N ^ 2 ≤ L * (q * q')) (h : A ^ 2 * L ≤ 4 * u * v) : -(u * q + v * q') ≤ A * N := by
  have hsq : (A * N) ^ 2 ≤ (u * q + v * q') ^ 2 := by
    have h2 : A ^ 2 * N ^ 2 ≤ A ^ 2 * (L * (q * q')) := mul_le_mul_of_nonneg_left hN (sq_nonneg A)
    have h4 : A ^ 2 * L * (q * q') ≤ 4 * u * v * (q * q') :=
      mul_le_mul_of_nonneg_right h (by positivity)
    nlinarith [sq_nonneg (u * q - v * q'), h2, h4]
  have hnn : 0 ≤ u * q + v * q' := by positivity
  exact (abs_le_of_sq_le_sq' hsq hnn).1

/-- A telescoping absorption: with `u_0 q_0 ≤ c`, the shifted bounds `hf`, `hg` and `u_i q_i ≥ 0`,
the total `c + ∑ f + ∑ g` is nonnegative. -/
theorem tsum_absorb {c : ℝ} {f g q u v : ℕ → ℝ} (h0 : u 0 * q 0 ≤ c)
    (hf : ∀ i, (u (i + 1) + v i) * q (i + 1) ≤ f i)
    (hg : ∀ i, -(u i * q i + v i * q (i + 1)) ≤ g i) (hu : ∀ i, 0 ≤ u i * q i)
    (sf : Summable f) (sg : Summable g) :
    0 ≤ c + ∑' i, f i + ∑' i, g i := by
  have key : ∀ n, u n * q n ≤ c + ∑ i ∈ Finset.range n, (f i + g i) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : u (n + 1) * q (n + 1) ≤ u n * q n + (f n + g n) := by
        nlinarith [hf n, hg n]
      linarith [ih, hstep]
  have htend : Filter.Tendsto (fun n => c + ∑ i ∈ Finset.range n, (f i + g i)) Filter.atTop
      (nhds (c + ∑' i, (f i + g i))) :=
    ((sf.add sg).hasSum.tendsto_sum_nat).const_add c
  have hge : 0 ≤ c + ∑' i, (f i + g i) :=
    ge_of_tendsto' htend fun n => le_trans (hu n) (key n)
  rwa [Summable.tsum_add sf sg, ← add_assoc] at hge

end S10

/-! ### S12: the scalar diagonal bound (arithmetic part of II.D (d)) -/

section S12

/-- Row I: the scalar diagonal bound (the arithmetic part of (d) in II.D). -/
theorem lastDiag_I {z T d e q W x₆ : ℝ}
    (hz : 0 < z) (hT : 0 ≤ T) (hTm : T ≤ 0.00407) (hd : 0 ≤ d) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hW0 : 0 ≤ W) (hW : W ≤ 1 / 18 + 4 / 3 * e + 5 / 9 * q) (hx6 : 0.16 ≤ x₆) :
    0.425 * (T * ((113 / 18) / z + (203 / 18) * W + 161 / 36 + (1309 / 18) * e
        + (2240 / 81) * q) + (272 / 9) * 0.030 ^ 2 * d / z) + 6 * 0.425 * 0.030 * (1 - x₆) * W
      ≤ (2.669 * T + 0.01157 * d) / z + 0.00358 + 2.17 * T + 0.114 * q + 0.285 * e := by
  have hTz : 0 ≤ T / z := div_nonneg hT hz.le
  have hdz : 0 ≤ d / z := div_nonneg hd hz.le
  have hTW : T * W ≤ 1 / 18 * T + 4 / 3 * (T * e) + 5 / 9 * (T * q) := by
    nlinarith [mul_le_mul_of_nonneg_left hW hT]
  have hTe : T * e ≤ 0.00407 * e := mul_le_mul_of_nonneg_right hTm he
  have hTq : T * q ≤ 0.00407 * q := mul_le_mul_of_nonneg_right hTm hq
  have hxW : (1 - x₆) * W ≤ 0.84 * (1 / 18) + 0.84 * (4 / 3) * e + 0.84 * (5 / 9) * q := by
    have h1 : (1 - x₆) * W ≤ 0.84 * W :=
      mul_le_mul_of_nonneg_right (by linarith) hW0
    nlinarith [h1, mul_le_mul_of_nonneg_left hW (show (0:ℝ) ≤ 0.84 by norm_num)]
  calc 0.425 * (T * ((113 / 18) / z + (203 / 18) * W + 161 / 36 + (1309 / 18) * e
          + (2240 / 81) * q) + (272 / 9) * 0.030 ^ 2 * d / z) + 6 * 0.425 * 0.030 * (1 - x₆) * W
      = 0.425 * (113 / 18) * (T / z) + 0.425 * (272 / 9) * 0.030 ^ 2 * (d / z)
        + 0.425 * (203 / 18) * (T * W) + 0.425 * (161 / 36) * T + 0.425 * (1309 / 18) * (T * e)
        + 0.425 * (2240 / 81) * (T * q) + 6 * 0.425 * 0.030 * ((1 - x₆) * W) := by ring
    _ ≤ (2.669 * T + 0.01157 * d) / z + 0.00358 + 2.17 * T + 0.114 * q + 0.285 * e := by
        rw [show (2.669 * T + 0.01157 * d) / z = 2.669 * (T / z) + 0.01157 * (d / z) by ring]
        linarith [hTW, hTe, hTq, hxW, hTz, hdz, hT, he, hq]

/-- Row II: the scalar diagonal bound (the arithmetic part of (d) in II.D). -/
theorem lastDiag_II {z T d e q W x₆ : ℝ}
    (hz : 0 < z) (hT : 0 ≤ T) (hTm : T ≤ 0.0037) (hd : 0 ≤ d) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hW0 : 0 ≤ W) (hW : W ≤ 1 / 18 + 4 / 3 * e + 5 / 9 * q) (hx6 : 0.307 ≤ x₆) :
    0.48 * (T * ((113 / 18) / z + (203 / 18) * W + 161 / 36 + (1309 / 18) * e
        + (2240 / 81) * q) + (272 / 9) * 0.0475 ^ 2 * d / z) + 6 * 0.48 * 0.0475 * (1 - x₆) * W
      ≤ (3.014 * T + 0.0328 * d) / z + 0.0053 + 2.45 * T + 0.114 * q + 0.285 * e := by
  have hTz : 0 ≤ T / z := div_nonneg hT hz.le
  have hdz : 0 ≤ d / z := div_nonneg hd hz.le
  have hTW : T * W ≤ 1 / 18 * T + 4 / 3 * (T * e) + 5 / 9 * (T * q) := by
    nlinarith [mul_le_mul_of_nonneg_left hW hT]
  have hTe : T * e ≤ 0.0037 * e := mul_le_mul_of_nonneg_right hTm he
  have hTq : T * q ≤ 0.0037 * q := mul_le_mul_of_nonneg_right hTm hq
  have hxW : (1 - x₆) * W ≤ 0.693 * (1 / 18) + 0.693 * (4 / 3) * e + 0.693 * (5 / 9) * q := by
    have h1 : (1 - x₆) * W ≤ 0.693 * W :=
      mul_le_mul_of_nonneg_right (by linarith) hW0
    nlinarith [h1, mul_le_mul_of_nonneg_left hW (show (0:ℝ) ≤ 0.693 by norm_num)]
  calc 0.48 * (T * ((113 / 18) / z + (203 / 18) * W + 161 / 36 + (1309 / 18) * e
          + (2240 / 81) * q) + (272 / 9) * 0.0475 ^ 2 * d / z) + 6 * 0.48 * 0.0475 * (1 - x₆) * W
      = 0.48 * (113 / 18) * (T / z) + 0.48 * (272 / 9) * 0.0475 ^ 2 * (d / z)
        + 0.48 * (203 / 18) * (T * W) + 0.48 * (161 / 36) * T + 0.48 * (1309 / 18) * (T * e)
        + 0.48 * (2240 / 81) * (T * q) + 6 * 0.48 * 0.0475 * ((1 - x₆) * W) := by ring
    _ ≤ (3.014 * T + 0.0328 * d) / z + 0.0053 + 2.45 * T + 0.114 * q + 0.285 * e := by
        rw [show (3.014 * T + 0.0328 * d) / z = 3.014 * (T / z) + 0.0328 * (d / z) by ring]
        linarith [hTW, hTe, hTq, hxW, hTz, hdz, hT, he, hq]

end S12

/-! ### S11: the two final collections -/

section S11

/-- Row I: from the assembled inequality (M4) deduce `lastSumI ≤ 0`. -/
theorem lastSum_I_of_total {x : Fin 7 → ℝ} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.16)
    (hd : 0 ≤ spread x) (hT0 : 0 ≤ correctionMass 0.030 x)
    (htm : correctionMass 0.030 x ≤ 0.00407)
    (h : 0.425 * (4 / (1 - 13 / 54 * z) - 2.898 - 0.576 / 27 * z) - 0.66
        + (0.852 + 0.308 * spreadGain x - 0.02 * z - 0.425 * (2.268 + 0.042 * z)) * (spread x / z)
        - 0.00275 + 0.425 * 0.030 * (7 + 13 * (spread x / z))
        + (0.1 * spread x * pairRatio x + 1.52 * (0.030 / 2.84) * spread x
            + 0.828 * correctionMass 0.030 x) / z
        - (2.669 * correctionMass 0.030 x + 0.01157 * spread x) / z - 0.00358
        - 2.17 * correctionMass 0.030 x ≤ 0) :
    lastSumI x z ≤ 0 := by
  rw [lastSumI]
  have hzne : z ≠ 0 := hz.ne'
  have h13 : (0:ℝ) < 1 - 13 / 54 * z := by nlinarith [hz']
  have h2407 : (0:ℝ) < 1 - 0.2407 * z := by nlinarith [hz']
  have hrecip : (1.7:ℝ) / (1 - 0.2407 * z) ≤ 0.425 * (4 / (1 - 13 / 54 * z)) := by
    have hle := one_div_le_one_div_of_le h13
      (by linarith [hz.le] : 1 - 13 / 54 * z ≤ 1 - 0.2407 * z)
    rw [show (0.425:ℝ) * (4 / (1 - 13 / 54 * z)) = 1.7 / (1 - 13 / 54 * z) by ring,
      show (1.7:ℝ) / (1 - 0.2407 * z) = 1.7 * (1 / (1 - 0.2407 * z)) by ring,
      show (1.7:ℝ) / (1 - 13 / 54 * z) = 1.7 * (1 / (1 - 13 / 54 * z)) by ring]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  have hdz : 0 ≤ spread x / z := div_nonneg hd hz.le
  have hTz : 0 ≤ correctionMass 0.030 x / z := div_nonneg hT0 hz.le
  have b1 : (0.852 + 0.308 * spreadGain x - 0.02 * z - 0.425 * (2.268 + 0.042 * z))
      * (spread x / z)
      = -0.1119 * (spread x / z) + 0.308 * (spreadGain x * (spread x / z))
        - 0.03785 * spread x := by field_simp; ring
  have b2 : (0.1 * spread x * pairRatio x + 1.52 * (0.030 / 2.84) * spread x
        + 0.828 * correctionMass 0.030 x) / z
      = 0.1 * (pairRatio x * (spread x / z)) + 1.52 * (0.030 / 2.84) * (spread x / z)
        + 0.828 * (correctionMass 0.030 x / z) := by field_simp
  have b3 : (2.669 * correctionMass 0.030 x + 0.01157 * spread x) / z
      = 2.669 * (correctionMass 0.030 x / z) + 0.01157 * (spread x / z) := by field_simp
  have b4 : ((0.058 + 0.308 * spreadGain x + 0.10 * pairRatio x) * spread x
        - 1.842 * correctionMass 0.030 x) / z
      = 0.058 * (spread x / z) + 0.308 * (spreadGain x * (spread x / z))
        + 0.10 * (pairRatio x * (spread x / z)) - 1.842 * (correctionMass 0.030 x / z) := by
    field_simp
  rw [b1, b2, b3] at h
  rw [b4]
  set rG := (1.7:ℝ) / (1 - 0.2407 * z) with hrG
  set rH := (4:ℝ) / (1 - 13 / 54 * z) with hrH
  set A2 := spreadGain x * (spread x / z) with hA2
  set A3 := pairRatio x * (spread x / z) with hA3
  set A4 := correctionMass 0.030 x / z with hA4
  set A1 := spread x / z with hA1
  set T := correctionMass 0.030 x with hT
  set d := spread x with hdd
  linarith [h, hrecip, hdz, hTz, htm, hd, hz.le]

/-- Row II: from the assembled inequality (M4) deduce `lastSumII ≤ 0`. -/
theorem lastSum_II_of_total {x : Fin 7 → ℝ} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.16)
    (hd : 0 ≤ spread x) (hT0 : 0 ≤ correctionMass 0.0475 x)
    (htm : correctionMass 0.0475 x ≤ 0.0037)
    (h : 0.48 * (4 / (1 - 13 / 54 * z) - 2.898 - 0.576 / 27 * z) - 0.66
        + (0.852 + 0.308 * spreadGain x - 0.02 * z - 0.48 * (2.268 + 0.042 * z)) * (spread x / z)
        - 0.0042 + 0.48 * 0.0475 * (7 + 13 * (spread x / z))
        + (0.1 * spread x * pairRatio x + 1.52 * (0.0475 / 2.693) * spread x
            + 0.828 * correctionMass 0.0475 x) / z
        - (3.014 * correctionMass 0.0475 x + 0.0328 * spread x) / z - 0.0053
        - 2.45 * correctionMass 0.0475 x ≤ 0) :
    lastSumII x z ≤ 0 := by
  rw [lastSumII]
  have hzne : z ≠ 0 := hz.ne'
  have h13 : (0:ℝ) < 1 - 13 / 54 * z := by nlinarith [hz']
  have h2407 : (0:ℝ) < 1 - 0.2407 * z := by nlinarith [hz']
  have hrecip : (1.92:ℝ) / (1 - 0.2407 * z) ≤ 0.48 * (4 / (1 - 13 / 54 * z)) := by
    have hle := one_div_le_one_div_of_le h13
      (by linarith [hz.le] : 1 - 13 / 54 * z ≤ 1 - 0.2407 * z)
    rw [show (0.48:ℝ) * (4 / (1 - 13 / 54 * z)) = 1.92 / (1 - 13 / 54 * z) by ring,
      show (1.92:ℝ) / (1 - 0.2407 * z) = 1.92 * (1 / (1 - 0.2407 * z)) by ring,
      show (1.92:ℝ) / (1 - 13 / 54 * z) = 1.92 * (1 / (1 - 13 / 54 * z)) by ring]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  have hdz : 0 ≤ spread x / z := div_nonneg hd hz.le
  have hTz : 0 ≤ correctionMass 0.0475 x / z := div_nonneg hT0 hz.le
  have b1 : (0.852 + 0.308 * spreadGain x - 0.02 * z - 0.48 * (2.268 + 0.042 * z))
      * (spread x / z)
      = -0.23664 * (spread x / z) + 0.308 * (spreadGain x * (spread x / z))
        - 0.04016 * spread x := by field_simp; ring
  have b2 : (0.1 * spread x * pairRatio x + 1.52 * (0.0475 / 2.693) * spread x
        + 0.828 * correctionMass 0.0475 x) / z
      = 0.1 * (pairRatio x * (spread x / z)) + 1.52 * (0.0475 / 2.693) * (spread x / z)
        + 0.828 * (correctionMass 0.0475 x / z) := by field_simp
  have b3 : (3.014 * correctionMass 0.0475 x + 0.0328 * spread x) / z
      = 3.014 * (correctionMass 0.0475 x / z) + 0.0328 * (spread x / z) := by field_simp
  have b4 : ((0.0536 + 0.308 * spreadGain x + 0.10 * pairRatio x) * spread x
        - 2.186 * correctionMass 0.0475 x) / z
      = 0.0536 * (spread x / z) + 0.308 * (spreadGain x * (spread x / z))
        + 0.10 * (pairRatio x * (spread x / z)) - 2.186 * (correctionMass 0.0475 x / z) := by
    field_simp
  rw [b1, b2, b3] at h
  rw [b4]
  set rG := (1.92:ℝ) / (1 - 0.2407 * z) with hrG
  set rH := (4:ℝ) / (1 - 13 / 54 * z) with hrH
  set A2 := spreadGain x * (spread x / z) with hA2
  set A3 := pairRatio x * (spread x / z) with hA3
  set A4 := correctionMass 0.0475 x / z with hA4
  set A1 := spread x / z with hA1
  set T := correctionMass 0.0475 x with hT
  set d := spread x with hdd
  linarith [h, hrecip, hdz, hTz, htm, hd, hz.le]

end S11


/-! ### S4: a lower bound for the mean coefficient -/

section S4

variable {x : Fin 7 → ℝ} {R : LastRow} {D : SixHarmonics}

/-- `meanCoeff` of a row in terms of `H`, `G`, `L₀` and the scalars. -/
theorem LastRow.core_meanCoeff (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) :
    (R.core x D).meanCoeff = -24 * (R.core x D).H - 1.8 - 6 * (R.core x D).G
      + 61.25 * (R.core x D).L₀
      + R.β * (2 * 1.55 * (506.25 / (13.5 - 4 * D.t) - 18.75) - 15.015625 * (1 + 6 * D.w)
        + 3378.515625 * D.z * D.eStar / (13.5 - 4 * D.t)) := by
  rw [Core.meanCoeff]
  simp only [LastRow.core, LastRow.params, TestCoeffs.Pc, TestCoeffs.C₁, TestCoeffs.Yc,
    TestCoeffs.Dp, TestCoeffs.Dc, sevenTest]
  ring

/-- S4: a lower bound for `ℳ - κ t R₀ - 6 - β c_E` by `6 δ + .285`. -/
theorem LastRow.core_meanCoeff_ge (hR : R = rowI ∨ R = rowII) (h : R.Region D) :
    6 * R.δ + 0.285 ≤ (R.core x D).meanCoeff - R.κ * D.t * D.R₀ - 6 - R.β * R.cE := by
  have hdt : (0:ℝ) < 13.5 - 4 * D.t := by nlinarith [h.t_le, h.z_le, h.t_pos]
  have hG := R.core_G (x := x) (D := D)
  have hL₀ := R.core_L₀ (x := x) (D := D)
  have hmean := R.core_meanCoeff x D
  have hR₀ : D.R₀ = 1 + 6 * D.eStar := rfl
  have hdiv1 : 37.5 + 100 / 9 * D.t ≤ 506.25 / (13.5 - 4 * D.t) := by
    rw [le_div_iff₀ hdt]; nlinarith [sq_nonneg D.t]
  have hdiv2 : 3378.515625 * (2 / 27) * (D.t * D.eStar)
      ≤ 3378.515625 * D.z * D.eStar / (13.5 - 4 * D.t) := by
    rw [le_div_iff₀ hdt]
    nlinarith [mul_nonneg (mul_nonneg h.t_pos.le h.t_pos.le) h.e_nonneg,
      mul_nonneg h.e_nonneg (sub_nonneg.mpr h.t_le)]
  set Hv := (R.core x D).H with hHv
  rcases hR with rfl | rfl
  · have hH := LastRow.core_H_le_I (x := x) h
    rw [← hHv] at hH
    rw [hmean, hG, hL₀, hR₀]
    simp only [rowI]
    set div1 := (506.25:ℝ) / (13.5 - 4 * D.t) with hdiv1def
    set div2 := (3378.515625:ℝ) * D.z * D.eStar / (13.5 - 4 * D.t) with hdiv2def
    nlinarith [hH, hdiv1, hdiv2, h.t_pos, h.e_nonneg, h.w_le, h.w_nonneg,
      mul_nonneg h.t_pos.le h.e_nonneg]
  · have hH := LastRow.core_H_le_II (x := x) h
    rw [← hHv] at hH
    rw [hmean, hG, hL₀, hR₀]
    simp only [rowII]
    set div1 := (506.25:ℝ) / (13.5 - 4 * D.t) with hdiv1def
    set div2 := (3378.515625:ℝ) * D.z * D.eStar / (13.5 - 4 * D.t) with hdiv2def
    nlinarith [hH, hdiv1, hdiv2, h.t_pos, h.e_nonneg, h.w_le, h.w_nonneg,
      mul_nonneg h.t_pos.le h.e_nonneg]

end S4

/-! ### S5: the projection cost -/

section S5

variable {x : Fin 7 → ℝ} {R : LastRow} {D : SixHarmonics}

@[simp] theorem LastRow.core_D (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) :
    (R.core x D).D = D := rfl

@[simp] theorem LastRow.core_P (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) :
    (R.core x D).P = R.params D := rfl

/-- `D₀` of a row in terms of `G` and `L_c`. -/
theorem LastRow.core_D₀ (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) :
    (R.core x D).D₀ = (R.core x D).G / R.C - (R.core x D).Lc ^ 2 * D.vStar / (32 * R.κ)
      - R.β * R.cD := by
  simp only [LastRow.core, Core.D₀, LastRow.params]

/-- `0 ≤ B` and `0 ≤ Z₀` in the range of a row. -/
theorem LastRow.Region.Z₀_nonneg (h : R.Region D) : 0 ≤ D.Z₀ := by
  have hB : (0:ℝ) ≤ D.B := by
    have h2 := h.e_nonneg; rw [SixScalars.eStar, le_div_iff₀ h.t_pos] at h2; linarith
  rw [SixScalars.Z₀]
  exact div_nonneg (by linarith [h.t_pos]) (by linarith [h.s_ge])

/-- The structural bound for the projection cost. -/
theorem projectionCost_le_aux {R₀ m₁ m₂ s Z v a b δ : ℝ}
    (hR₀ : 0 ≤ R₀) (hs : 0.9769 ≤ s) (hm1 : m₁ ≤ a * v) (ha : 0 ≤ a)
    (_hm2nn : 0 ≤ m₂) (hm2 : m₂ ≤ b) (hb : 0 ≤ b) (hZnn : 0 ≤ Z) (hZ : Z ≤ 0.16)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hfin : a / 4 / (18 * 0.9769) + 0.015 * b * 0.16 / 4 ≤ δ) :
    R₀ * (m₁ / (18 * s) * (1 - v) + 0.015 * m₂ * Z * v * (1 - v)) ≤ R₀ * δ := by
  have h18s : 0 < 18 * s := by linarith
  have hvv : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * v - 1)]
  have hvv0 : 0 ≤ v * (1 - v) := mul_nonneg hv0 (by linarith)
  have hm1v : m₁ * (1 - v) ≤ a / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hm1 (by linarith : (0:ℝ) ≤ 1 - v), hvv, ha]
  have ht1 : m₁ / (18 * s) * (1 - v) ≤ a / 4 / (18 * 0.9769) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h18s (by norm_num)]
    nlinarith [hm1v, hs, ha]
  have ht2 : 0.015 * m₂ * Z * v * (1 - v) ≤ 0.015 * b * 0.16 / 4 := by
    have s1 : m₂ * Z ≤ b * 0.16 := mul_le_mul hm2 hZ hZnn hb
    have s2 : m₂ * Z * (v * (1 - v)) ≤ b * 0.16 * (1 / 4) :=
      mul_le_mul s1 hvv hvv0 (by positivity)
    nlinarith [s2]
  calc R₀ * (m₁ / (18 * s) * (1 - v) + 0.015 * m₂ * Z * v * (1 - v))
      ≤ R₀ * (a / 4 / (18 * 0.9769) + 0.015 * b * 0.16 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith [ht1, ht2]) hR₀
    _ ≤ R₀ * δ := mul_le_mul_of_nonneg_left hfin hR₀

/-- S5: the projection cost is at most `δ R₀`. -/
theorem LastRow.core_projectionCost_le (hR : R = rowI ∨ R = rowII) (h : R.Region D) :
    (R.core x D).projectionCost ≤ R.δ * D.R₀ := by
  have hR₀nn : 0 ≤ D.R₀ := by simp only [SixScalars.R₀]; linarith [h.e_nonneg]
  have hZnn := h.Z₀_nonneg
  rw [Core.projectionCost, mul_comm R.δ D.R₀]
  simp only [LastRow.core_D, LastRow.core_P]
  rcases hR with rfl | rfl
  · -- row I
    have hD₀ : (5.59 : ℝ) ≤ (rowI.core x D).D₀ := by
      rw [rowI.core_D₀, rowI.core_G, rowI.core_Lc]
      simp only [rowI]
      have hGC : (7.59 : ℝ) ≤ (0.36 + 0.425 * (0.756 - 7 * 0.030)) / 0.078 := by
        rw [le_div_iff₀ (by norm_num)]; norm_num
      have hLc : (58.125 * 0.425 : ℝ) ^ 2 * D.vStar / (32 * 11.8) ≤ 1.6162 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [h.v_le]
      linarith [hGC, hLc]
    have hDHval : (rowI.core x D).DH = 5.11785 := by rw [rowI.core_DH]; norm_num [rowI]
    have hmax1 : max 0 ((rowI.core x D).DH - (rowI.core x D).D₀) = 0 := by
      rw [max_eq_left]; rw [hDHval]; linarith [hD₀]
    have hmaxDD : max (rowI.core x D).D₀ (rowI.core x D).DH = (rowI.core x D).D₀ := by
      rw [max_eq_left]; rw [hDHval]; linarith [hD₀]
    rw [hmax1, hmaxDD, show (rowI.params D).DF = 10.17 by simp only [LastRow.params, rowI]]
    have hm2 : max 0 ((10.17 : ℝ) - (rowI.core x D).D₀) ≤ 4.58 :=
      max_le (by norm_num) (by linarith [hD₀])
    refine (projectionCost_le_aux (a := 0) (δ := 0.00275) hR₀nn h.s_ge (by norm_num) le_rfl
      (le_max_left _ _) hm2 (by norm_num) hZnn h.Z₀_le h.v_nonneg h.v_le
      (by norm_num)).trans_eq (by norm_num [rowI])
  · -- row II
    have hDHval : (rowII.core x D).DH = 5.78016 := by rw [rowII.core_DH]; norm_num [rowII]
    have hD₀le : (rowII.core x D).DH - (rowII.core x D).D₀ ≤ 0.0882 * D.vStar := by
      rw [hDHval, rowII.core_D₀, rowII.core_G, rowII.core_Lc]
      simp only [rowII]
      have hGC : (7.611891 : ℝ) ≤ (0.36 + 0.48 * (0.756 - 7 * 0.0475)) / 0.074 := by
        rw [le_div_iff₀ (by norm_num)]; norm_num
      have hLc : (58.125 * 0.48 : ℝ) ^ 2 * D.vStar / (32 * 14) ≤ 1.737526 * D.vStar := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [h.v_nonneg]
      nlinarith [hGC, hLc, h.v_le]
    have hm1 : max 0 ((rowII.core x D).DH - (rowII.core x D).D₀) ≤ 0.0882 * D.vStar :=
      max_le (by nlinarith [h.v_nonneg]) hD₀le
    have hm2 : max 0 ((10.16 : ℝ) - max (rowII.core x D).D₀ (rowII.core x D).DH) ≤ 4.37984 := by
      refine max_le (by norm_num) ?_
      rw [hDHval]
      linarith [le_max_right (rowII.core x D).D₀ (5.78016 : ℝ)]
    rw [show (rowII.params D).DF = 10.16 by simp only [LastRow.params, rowII]]
    refine (projectionCost_le_aux (δ := 0.0042) hR₀nn h.s_ge hm1 (by norm_num) (le_max_left _ _)
      hm2 (by norm_num) hZnn h.Z₀_le h.v_nonneg h.v_le (by norm_num)).trans_eq (by norm_num [rowII])

end S5

/-! ### S6: the variance cost -/

section S6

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

end S6

/-! ### S7: the bounds for r_phi -/

section S7

variable {x : Fin 7 → ℝ} {R : LastRow} {D : SixHarmonics}

/-- The bounds for `r_φ`, abstractly. -/
theorem rphi_bounds_aux {G Lc W μ y : ℝ} (hG : 0 ≤ G) (hLc : 0 ≤ Lc)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμy : 1 ≤ y * μ) (hy1 : y ≤ 1.013)
    (h28GLc : 28 * G ≤ Lc) (hW0 : 0 < 2 * W)
    (hlo : 0.90 * (2 * W) ≤ 28 * G + Lc) (hhi : 28 * G + Lc * 1.013 ≤ 2 * W) :
    0.90 ≤ (28 * G * μ + Lc * y) / (2 * W) ∧ (28 * G * μ + Lc * y) / (2 * W) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hW0]
    have hLcy : Lc / μ ≤ Lc * y := by rw [div_le_iff₀ hμ0]; nlinarith [hμy]
    have hid : 28 * G * μ + Lc / μ - (28 * G + Lc) = (1 - μ) * (Lc / μ - 28 * G) := by
      field_simp; ring
    have hp : 0 ≤ (1 - μ) * (Lc / μ - 28 * G) := by
      apply mul_nonneg (by linarith)
      rw [sub_nonneg, le_div_iff₀ hμ0]; nlinarith [h28GLc, hμ1]
    linarith [hLcy, hid, hp, hlo]
  · rw [div_le_iff₀ hW0]
    nlinarith [hhi, mul_nonneg hG (by linarith [hμ1] : (0:ℝ) ≤ 1 - μ),
      mul_nonneg hLc (by linarith [hy1] : (0:ℝ) ≤ 1.013 - y)]

/-- S7: the `r_φ` of a row lies in `[0.90, 1]`. -/
theorem LastRow.core_rphi (hR : R = rowI ∨ R = rowII) {μ y : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμy : 1 ≤ y * μ) (hy1 : y ≤ 1.013) :
    0.90 ≤ (28 * (R.core x D).G * μ + (R.core x D).Lc * y) / (2 * (R.core x D).W)
      ∧ (28 * (R.core x D).G * μ + (R.core x D).Lc * y) / (2 * (R.core x D).W) ≤ 1 := by
  rcases hR with rfl | rfl
  · rw [rowI.core_W, rowI.core_Lc, rowI.core_G]
    simp only [rowI]
    exact rphi_bounds_aux (by norm_num) (by norm_num) hμ0 hμ1 hμy hy1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [rowII.core_W, rowII.core_Lc, rowII.core_G]
    simp only [rowII]
    exact rphi_bounds_aux (by norm_num) (by norm_num) hμ0 hμ1 hμy hy1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end S7

/-! ### S8: the degree-two coefficient Q2 -/

section S8

variable {x : Fin 7 → ℝ} {D : SixHarmonics}



/-- S8 (row I): the degree-two coefficient `Q_2` is large. -/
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

/-- S8 (row II): the degree-two coefficient `Q_2` is large. -/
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

end S8

/-! ### S9: the degree lemmas for the tail -/

section S9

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

/-- S9 (degree four): the contribution of degree four to the tail is at least `(9.6 + ch) q_4`. -/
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

/-- S9 (degree six): the contribution of degree six to the tail is at least `(25.904 + ch) q_6`. -/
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

/-- S9 (degree `j ≥ 8`): the tail contribution of a high degree is at least `(.088 λ_j + ch) q_j`. -/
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
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (j : ℝ) - 8) (by linarith : (0:ℝ) ≤ (j : ℝ) + 13)]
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

end S9

end HarmonicMap
