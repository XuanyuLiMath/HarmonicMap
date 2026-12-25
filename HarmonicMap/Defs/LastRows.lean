module

public import HarmonicMap.Defs.ComparisonCore

/-!
# The constants of the two final tests of II.D

`main.tex` lines 3737–3743. The two inequalities (E.25a) and (E.25b) are each an instance of the
core inequality (E.12) for the test `sevenTest τ x` with a particular choice of the constants of
`CoreParams`. The structure `LastRow` packages the fifteen numbers of one row of the table in II.D,
and `LastRow.core` assembles the `Core` to which the core inequality is applied. `LastRow.Region`
records what is known about the scalars of the link in the range of a row.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The constants of one row of the table in II.D (`main.tex` lines 3737–3743). -/
structure LastRow where
  /-- The weight `β` of the trace. -/
  β : ℝ
  /-- The number `τ` with `p_i = τ (1 / x_i - 1)`; the argument of `sevenTest`. -/
  τ : ℝ
  /-- The weight `κ` for the mean cost. -/
  κ : ℝ
  /-- The constant `C` of (E.ID). -/
  C : ℝ
  /-- The paper's `D_-'`. -/
  Dm' : ℝ
  /-- The weight of `(V · y)²` in the bound for the cross term. -/
  cD : ℝ
  /-- The weight of `|y|²` in the bound for the cross term. -/
  cE : ℝ
  /-- The paper's `D_F`, the weight of the first harmonic of `V · p`. -/
  DF : ℝ
  /-- The weight `C_Z` of `q_2 + U` for the slopes of the correction. -/
  CZ : ℝ
  /-- The weight `V_c` of `q_2 + U` for the variance. -/
  Vc : ℝ
  /-- The projection-cost margin `δ`. -/
  δ : ℝ
  /-- The lower bound for the eigenvalues `x_i`. -/
  lo : ℝ
  /-- The upper bound for the eigenvalues `x_i`. -/
  hi : ℝ
  /-- The upper bound for the spread `d`. -/
  dm : ℝ
  /-- The upper bound for the correction mass `T`. -/
  Tm : ℝ

/-- Row I, for `.08 ≤ d`. -/
noncomputable def rowI : LastRow :=
  ⟨0.425, 0.030, 11.8, 0.078, 2.87, 0.89, 0.87, 10.17, 0.0868, 0.154, 0.00275, 0.16, 1.84, 0.1176,
    0.00407⟩

/-- Row II, for `d < .08`. -/
noncomputable def rowII : LastRow :=
  ⟨0.48, 0.0475, 14, 0.074, 2.6, 0.38, 1.067, 10.16, 0.0876, 0.144, 0.0042, 0.307, 1.693, 0.08,
    0.0037⟩

/-- The `CoreParams` of a row; `ρ₀, ρ₁` keep the reciprocal exact. -/
noncomputable def LastRow.params (R : LastRow) (D : SixHarmonics) : CoreParams where
  β := R.β
  ρ₀ := 1 / (1 - 13 / 54 * D.z)
  ρ₁ := D.t / (1 - 8 / 27 * D.t) / (18 * (1 - 13 / 54 * D.z))
  σ := 6
  κ := R.κ
  C := R.C
  Dm' := R.Dm'
  Df := 58.25
  η := R.τ
  cD := R.cD
  cE := R.cE
  DF := R.DF
  CZ := R.CZ
  Vc := R.Vc

/-- The `Core` of a row, applied to the test `sevenTest τ x` and the scalars `D`. -/
noncomputable def LastRow.core (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) : Core :=
  ⟨sevenTest R.τ x, R.params D, D⟩

/-- What is known about the scalars in the range of a row (the bounds (E.1), (E.13), (E.17) with the
quantities of II.D). -/
structure LastRow.Region (R : LastRow) (D : SixHarmonics) : Prop where
  /-- `z > 0`. -/
  z_pos : 0 < D.z
  /-- `z ≤ .16`. -/
  z_le : D.z ≤ 0.16
  /-- `t > 0`. -/
  t_pos : 0 < D.t
  /-- `t ≤ z`. -/
  t_le : D.t ≤ D.z
  /-- `s ≥ .9769`. -/
  s_ge : 0.9769 ≤ D.s
  /-- `s ≤ 1`. -/
  s_le : D.s ≤ 1
  /-- `w ≥ 0`. -/
  w_nonneg : 0 ≤ D.w
  /-- `w ≤ .0236`. -/
  w_le : D.w ≤ 0.0236
  /-- `e_* ≥ 0`. -/
  e_nonneg : 0 ≤ D.eStar
  /-- `Z₀ ≤ .16`. -/
  Z₀_le : D.Z₀ ≤ 0.16
  /-- `B ≤ .0036`. -/
  B_le : D.B ≤ 0.0036
  /-- `∑ x_i = 7`. -/
  sum_x : ∑ i, D.x i = 7
  /-- `R.lo ≤ x_i`. -/
  lo_le : ∀ i, R.lo ≤ D.x i
  /-- `x_i ≤ R.hi`. -/
  le_hi : ∀ i, D.x i ≤ R.hi
  /-- `d ≤ R.dm`. -/
  spread_le : spread D.x ≤ R.dm
  /-- `T ≤ R.Tm`. -/
  corr_le : correctionMass R.τ D.x ≤ R.Tm
  /-- `v_* ≥ 0`. -/
  v_nonneg : 0 ≤ D.vStar
  /-- `v_* ≤ 1`. -/
  v_le : D.vStar ≤ 1
  /-- `q_j ≥ 0`. -/
  q_nonneg : ∀ j, 0 ≤ D.q j
  /-- `U ≥ 0`. -/
  U_nonneg : 0 ≤ D.U

end HarmonicMap
