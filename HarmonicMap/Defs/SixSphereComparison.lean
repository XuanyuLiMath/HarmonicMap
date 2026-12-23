module

public import HarmonicMap.Defs.SixSphereArray
public import HarmonicMap.Defs.SixSphereHarmonics
public import HarmonicMap.Defs.SixSphereMoments

/-!
# The coefficients of the comparison (E.12)

`main.tex` lines 1404–1595. `Comparison.sum` is the right-hand side of (E.12) for a test `T`
(`TestCoeffs`), auxiliary constants `P` (`ComparisonParams`) and the scalars `D` of a link
(`SixHarmonics`). `Comparison.Admissible` lists the conditions on the constants. Names follow the
paper; the letters that the paper uses twice are renamed in the docstrings.

`lastSumI` and `lastSumII` are the right-hand sides of the two final inequalities (E.25a) and
(E.25b).
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The auxiliary constants of (E.12) (`main.tex` lines 1471 and 1539–1566). -/
structure ComparisonParams where
  /-- The weight `β` of the trace. -/
  β : ℝ
  /-- The point `u₀` of the tangent line to the reciprocal. -/
  u₀ : ℝ
  /-- The weight `σ` for the variance cost. -/
  σ : ℝ
  /-- The weight `κ` for the mean cost. -/
  κ : ℝ
  /-- The constant `C` of (E.ID). -/
  C : ℝ
  /-- The paper's `D_-'`. -/
  Dm' : ℝ
  /-- The paper's `D_f`, a bound for `H^{[r]}(fP)` on linear `f`. -/
  Df : ℝ
  /-- The paper's `V_φ`, a bound for `Var((φ - r_φ)²)`. -/
  Vφ : ℝ

/-- A test, auxiliary constants, and the scalars of a link. -/
structure Comparison where
  /-- The test array. -/
  T : TestCoeffs
  /-- The auxiliary constants. -/
  P : ComparisonParams
  /-- The scalars of the link. -/
  D : SixHarmonics

/-- `ν_j = (j + 1) (j + 4)` (`main.tex` line 1367). -/
noncomputable def nuDegree (j : ℕ) : ℝ := ((j : ℝ) + 1) * ((j : ℝ) + 4)

/-- `c_j = (j - 1) (j + 8)` (`main.tex` line 1367). -/
noncomputable def cDegree (j : ℕ) : ℝ := ((j : ℝ) - 1) * ((j : ℝ) + 8)

/-- `D_f` bounds `H^{[r]}(fP) = 12.25 r ‖f‖² - (r - 2) ∫ |∇u|² f²` on linear functions `f`
(`main.tex` lines 1502–1505). -/
def IsLinearBound {k : ℕ} (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (r Df : ℝ) : Prop :=
  ∀ b : EuclideanSpace ℝ (Fin 7),
    12.25 * r * (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 7)), b⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
      - (r - 2) * (∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : EuclideanSpace ℝ (Fin 7)), b⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
    ≤ Df * ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 7)), b⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

namespace TestCoeffs

variable (T : TestCoeffs)

/-- `b₂ = 2.25 b²`. -/
noncomputable def b₂ : ℝ := 2.25 * T.b ^ 2

/-- `A' = (r - 1) a² / 5`. -/
noncomputable def A' : ℝ := (T.r - 1) * T.a ^ 2 / 5

/-- `h₀ = 4.5 a b - .52 (r - 1) a²`. -/
noncomputable def h₀ : ℝ := 4.5 * T.a * T.b - 0.52 * (T.r - 1) * T.a ^ 2

/-- `T₀ = 2.5 b₂ - h₀`. -/
noncomputable def T₀ : ℝ := 2.5 * T.b₂ - T.h₀

/-- The paper's `L = 13.5 + .25 ε a² + 30 A'`. -/
noncomputable def L : ℝ := 13.5 + 0.25 * (T.r - 6) * T.a ^ 2 + 30 * T.A'

/-- `τ = (4 + ε) / D_c`. -/
noncomputable def τ : ℝ := (4 + (T.r - 6)) / T.Dc

/-- `δ_z = τ - 1/18`. -/
noncomputable def δz : ℝ := T.τ - 1 / 18

/-- `α = (4 + ε) (C₁ / D_c)²`. -/
noncomputable def α : ℝ := (4 + (T.r - 6)) * (T.C₁ / T.Dc) ^ 2

/-- `D_s = 13.5 (.25) ε b² / D_c`. -/
noncomputable def Ds : ℝ := 13.5 * 0.25 * (T.r - 6) * T.b ^ 2 / T.Dc

/-- The paper's `T = 14 (r - 1) a - 15.75 b + P_c c` (`main.tex` line 1522), `T_f` in II.D. -/
noncomputable def Tf : ℝ := 14 * (T.r - 1) * T.a - 15.75 * T.b + T.Pc * T.c

/-- `K₁ = (14 - 1.75 r) a + 15.75 b`. -/
noncomputable def K₁ : ℝ := (14 - 1.75 * T.r) * T.a + 15.75 * T.b

end TestCoeffs

namespace Comparison

variable (K : Comparison)

/-- `F₀` of (E.11). -/
noncomputable def F₀ : ℝ :=
  K.T.α * ((1 - 2 * K.P.u₀ + K.T.δz * K.D.z) / (1 - K.P.u₀) ^ 2) - K.T.Ds / K.D.z - K.T.L / 18
    - 3.5 * K.T.b₂ - 0.8 * K.T.A' * (1 + 2 * K.D.z / 27)

/-- `F₁` of (E.11). -/
noncomputable def F₁ : ℝ := 4.2 * K.T.A' + K.T.T₀ * (1 + K.D.z / 18)

/-- `B_*` of (E.11). -/
noncomputable def BStar : ℝ :=
  (K.T.L + 0.8 * K.T.A' * K.D.z + 4.8 * K.T.A' * (K.D.w + K.D.z / 18) + K.T.T₀ * spread K.D.x
    + K.T.α * K.D.z / (1 - K.P.u₀) ^ 2) / 18

/-- `G = .36 + β T₀`. -/
noncomputable def G : ℝ := 0.36 + K.P.β * K.T.T₀

/-- `H = β B_* + .36 d / 18`. -/
noncomputable def H : ℝ := K.P.β * K.BStar + 0.36 * spread K.D.x / 18

/-- `L₀ = β A'`. -/
noncomputable def L₀ : ℝ := K.P.β * K.T.A'

/-- `J_* = 18 β h₀`. -/
noncomputable def JStar : ℝ := 18 * K.P.β * K.T.h₀

/-- `L_c = 2 Y_c β a c`. -/
noncomputable def Lc : ℝ := 2 * K.T.Yc * K.P.β * K.T.a * K.T.c

/-- `W = 52.5 L₀ + 16 G + 5.4`. -/
noncomputable def W : ℝ := 52.5 * K.L₀ + 16 * K.G + 5.4

/-- `W_j = 36.25 + 12.5 / ν_j`. -/
noncomputable def Wj (j : ℕ) : ℝ := 36.25 + 12.5 / nuDegree j

/-- `D_H = 26.25 L₀ + J_*`. -/
noncomputable def DH : ℝ := 26.25 * K.L₀ + K.JStar

/-- `D_- = (110 L₀ + 5 J_*) / 7`. -/
noncomputable def Dm : ℝ := (110 * K.L₀ + 5 * K.JStar) / 7

/-- `A_f = β (2 T ℓ - D_f ℓ² - Y_c c²) - 35 L₀ - D_-'`. -/
noncomputable def Af : ℝ :=
  K.P.β * (2 * K.T.Tf * K.T.ℓ - K.P.Df * K.T.ℓ ^ 2 - K.T.Yc * K.T.c ^ 2) - 35 * K.L₀ - K.P.Dm'

/-- `D_F = 26.25 L₀ + D_-' + (β ℓ K₁ + D_-')² / A_f`. -/
noncomputable def DF : ℝ :=
  26.25 * K.L₀ + K.P.Dm' + (K.P.β * K.T.ℓ * K.T.K₁ + K.P.Dm') ^ 2 / K.Af

/-- `D₀ = G / C - L_c² v_* / (32 κ)`. -/
noncomputable def D₀ : ℝ := K.G / K.P.C - K.Lc ^ 2 * K.D.vStar / (32 * K.P.κ)

/-- `r_φ = (28 G μ + L_c a_* / √s) / (2 W)`. -/
noncomputable def rφ : ℝ :=
  (28 * K.G * lengthMean K.D.x + K.Lc * lengthWeight K.D.s K.D.x / √K.D.s) / (2 * K.W)

/-- `V_c = W² V_φ / (4 σ)`. -/
noncomputable def Vc : ℝ := K.W ^ 2 * K.P.Vφ / (4 * K.P.σ)

/-- The projection cost `𝒟 = R₀ ([D_H - D₀]₊ (1 - v_*) / (18 s)
+ .015 [D_F - max(D₀, D_H)]₊ Z₀ v_* (1 - v_*))`. -/
noncomputable def projectionCost : ℝ :=
  K.D.R₀ * (max 0 (K.DH - K.D₀) / (18 * K.D.s) * (1 - K.D.vStar)
    + 0.015 * max 0 (K.DF - max K.D₀ K.DH) * K.D.Z₀ * K.D.vStar * (1 - K.D.vStar))

/-- The paper's `ℳ`, the coefficient of the mean before its costs. -/
noncomputable def meanCoeff : ℝ :=
  -24 * K.H - 1.8 - 6 * K.G + 61.25 * K.L₀
    + K.P.β * (2 * K.T.c * (K.T.Pc * K.T.C₁ / K.T.Dp K.D.t - K.T.Yc * K.T.a)
      - 6.25 * K.T.c ^ 2 * (1 + K.T.r * K.D.w)
      + K.T.Pc ^ 2 * K.T.c ^ 2 * K.D.z * K.D.eStar / K.T.Dp K.D.t)

/-- `Q_2`. -/
noncomputable def Q₂ : ℝ :=
  2.4 - 10 * K.H + 8 * K.G + K.JStar + K.L₀ * (36.25 + 100 / 18 - 5 * K.D.x 0 / 3)
    - 4 / 11 * (1 - K.D.θ) * (9 + 8 * K.G + K.JStar + K.L₀ * Wj 2)
    - (1.2 * K.G + 4 * K.JStar / 9 - 5 * K.L₀ / 9 + 14 / 9 * (K.Dm - K.P.Dm')) * K.D.θ

/-- `Q_j` for `j ≥ 4`. -/
noncomputable def Q (j : ℕ) : ℝ :=
  K.H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
    + K.G * (8 - 0.40 * spread K.D.x) + K.JStar
    + K.L₀ * (36.25 + 100 / nuDegree j - 85 * K.D.x 0 / 8)
    - 2 * (j : ℝ) / (2 * (j : ℝ) + 7)
      * (0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
        + 8 * K.G + K.JStar + K.L₀ * Wj j)

/-- `A_j = .18 (c_j - 22) - 16 G - 52.5 L₀ - 2 J_*`. -/
noncomputable def A (j : ℕ) : ℝ :=
  0.18 * (cDegree j - 22) - 16 * K.G - 52.5 * K.L₀ - 2 * K.JStar

/-- The right-hand side of (E.12) (`main.tex` lines 1568–1578). -/
noncomputable def sum : ℝ :=
  K.P.β * K.F₀ - 0.66
    + (0.852 + 0.308 * spreadGain K.D.x - 0.02 * K.D.z - K.P.β * K.F₁) * K.D.m
    + (K.H - 0.10 - 0.13 * (K.D.x 0 - 1)) * K.D.rOdd
    + (K.meanCoeff - K.P.κ * K.D.t * K.D.R₀ - K.P.σ) * K.D.eStar
    - K.projectionCost - K.Vc * (K.D.q 2 + K.D.U) + K.Q₂ * K.D.q 2
    + (∑' i : ℕ, K.Q (2 * i + 4) * K.D.q (2 * i + 4))
    + ∑' i : ℕ, K.A (2 * i + 2) * K.D.N (2 * i + 2)

/-- The conditions on the constants in (E.12) (`main.tex` lines 1471, 1539–1566). The condition on
`D_f` involves the link and is stated separately, as `IsLinearBound`. -/
structure Admissible : Prop where
  /-- `β > 0`. -/
  β_pos : 0 < K.P.β
  /-- `0 ≤ u₀`. -/
  u₀_nonneg : 0 ≤ K.P.u₀
  /-- `u₀ < 1`. -/
  u₀_lt : K.P.u₀ < 1
  /-- `σ > 0`. -/
  σ_pos : 0 < K.P.σ
  /-- `κ > 0`. -/
  κ_pos : 0 < K.P.κ
  /-- `C` satisfies (E.ID). -/
  C_moment : IsInverseMomentConstant K.D.s K.D.x K.P.C
  /-- `J_* ≥ 2.5 L₀`. -/
  L₀_le : 2.5 * K.L₀ ≤ K.JStar
  /-- `A_f > 0`. -/
  Af_pos : 0 < K.Af
  /-- `D_F ≥ D_H`. -/
  DH_le : K.DH ≤ K.DF
  /-- `G > 0`. -/
  G_pos : 0 < K.G
  /-- `D₀ ≥ 0`. -/
  D₀_nonneg : 0 ≤ K.D₀
  /-- `0 ≤ D_-'`. -/
  Dm'_nonneg : 0 ≤ K.P.Dm'
  /-- `D_-' ≤ D_-`. -/
  Dm'_le : K.P.Dm' ≤ K.Dm
  /-- `V_φ ≥ Var((φ - r_φ)²)`. -/
  variance_le : lengthVariance K.D.x K.rφ ≤ K.P.Vφ

end Comparison

/-- `T = ∑ x_i p_i²` for `p_i = τ (1 / x_i - 1)` (`main.tex` lines 3755–3769). -/
noncomputable def correctionMass (τ : ℝ) (x : Fin 7 → ℝ) : ℝ :=
  ∑ i, x i * (τ * (1 / x i - 1)) ^ 2

/-- The right-hand side of (E.25a), for `τ = .030`. -/
noncomputable def lastSumI (x : Fin 7 → ℝ) (z : ℝ) : ℝ :=
  1.7 / (1 - 0.2407 * z) - 1.811 - 0.0091 * z - 0.0379 * spread x
    - 1.803 * correctionMass 0.030 x
    + ((0.058 + 0.308 * spreadGain x + 0.10 * pairRatio x) * spread x
      - 1.842 * correctionMass 0.030 x) / z

/-- The right-hand side of (E.25b), for `τ = .0475`. -/
noncomputable def lastSumII (x : Fin 7 → ℝ) (z : ℝ) : ℝ :=
  1.92 / (1 - 0.2407 * z) - 1.904 - 0.0103 * z - 0.0402 * spread x
    - 2.04 * correctionMass 0.0475 x
    + ((0.0536 + 0.308 * spreadGain x + 0.10 * pairRatio x) * spread x
      - 2.186 * correctionMass 0.0475 x) / z

end HarmonicMap
