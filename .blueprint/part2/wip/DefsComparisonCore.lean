module

public import HarmonicMap.Defs.SixSphereComparison
public import HarmonicMap.Defs.SixSphereExterior

/-!
# The core of the comparison (E.12)

`main.tex` lines 1404–1675. The comparison (E.12) is used three times: for the plain tests of II.3,
for the test with a diagonal correction in II.5 (lines 2007–2288) and for the two tests of II.D
(lines 3728–4177). `Core.sum` is the common right-hand side for a test `T` with a diagonal
correction, before the sign of (E.B1), the bounds for the degrees `j ≥ 4` and the sign of the trace
are used. `Core.Admissible` lists the conditions on the constants.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The constants of the core inequality. -/
structure CoreParams where
  /-- The weight `β` of the trace. -/
  β : ℝ
  /-- The constant term of the lower bound for the reciprocal `1 / (1 + w - τ z)`. -/
  ρ₀ : ℝ
  /-- The slope of that lower bound in `1 - 18 w / z`. -/
  ρ₁ : ℝ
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
  /-- The number `η` with `x_i p_i = η (1 - x_i)`. -/
  η : ℝ
  /-- The weight of `(V · y)²` in the bound for the cross term of `V` and the correction. -/
  cD : ℝ
  /-- The weight of `|y|²` in the bound for the cross term. -/
  cE : ℝ
  /-- The paper's `D_F`, the weight of the first harmonic of `V · p`. -/
  DF : ℝ
  /-- The weight of `q_2 + U` for the slopes of the correction. -/
  CZ : ℝ
  /-- The weight of `q_2 + U` for the variance. -/
  Vc : ℝ

namespace TestCoeffs

variable (T : TestCoeffs)

/-- `ρ = 2.25 b k_Z`. -/
noncomputable def ρ : ℝ := 2.25 * T.b * T.kZ

/-- `K_Z = 14 - 1.75 r + 15.75 k_Z`. -/
noncomputable def KZ : ℝ := 14 - 1.75 * T.r + 15.75 * T.kZ

/-- `T_p = ∑ x_i p_i²`. -/
noncomputable def correction (x : Fin 7 → ℝ) : ℝ := ∑ i, x i * T.p i ^ 2

end TestCoeffs

section Link

variable {k : ℕ} (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
  (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))

/-- The diagonal correction `V_Z = Z / √s`, `V_Z e_i = p_i V e_i`. -/
noncomputable def corrMap (T : TestCoeffs) :
    EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (normalizedHarmonic u).comp (sourceDiag e T.p)

/-- The linear part `(a A + Z) / √s` of the test function. -/
noncomputable def rotMap (T : TestCoeffs) :
    EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (normalizedHarmonic u).comp (sourceDiag e fun i => T.a + T.p i)

/-- `‖(a A + Z) ξ ∧ z_o‖² / s`, the odd part of the exterior square of the test function; it is kept
for (E.JW). -/
noncomputable def oddReserve (T : TestCoeffs) : ℝ :=
  ∫ ξ, (‖rotMap u e T ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 - ⟪rotMap u e T ξ, oddPart u ξ⟫ ^ 2)
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- The part of the trace that is quadratic in the diagonal correction. -/
noncomputable def diagSquare (x : Fin 7 → ℝ) (T : TestCoeffs) : ℝ :=
  (1 + 0.75 * T.r) * T.correction x
    + (T.r - 1) * ∑ i, T.p i ^ 2 * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
    + 2.25 * T.kZ ^ 2 * ∑ i, x i * T.p i ^ 2 * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
    + (4.5 * T.kZ - (T.r - 1)) * ∫ ξ, currentPairing (d := 6) u (fun ζ => corrMap u e T ζ)
        (corrMap u e T) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

end Link

/-- The left side of (E.B1) without the `H_*` term. -/
noncomputable def stressSum (D : SixHarmonics) : ℝ :=
  -0.66 + (0.852 + 0.308 * spreadGain D.x - 0.02 * D.z) * D.m
    + 0.02 * spread D.x * (1 - 18 * (D.w / D.z))
    - (0.10 + 0.13 * (D.x 0 - 1)) * D.rOdd
    + 0.36 * D.deltaPhi
    + ∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
      + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
          - 2.1) * D.M (2 * i)
      + 0.18 * (cDegree (2 * i) - 22) * D.N (2 * i))

/-- A test, the constants of the core inequality, and the scalars of a link. -/
structure Core where
  /-- The test array. -/
  T : TestCoeffs
  /-- The constants. -/
  P : CoreParams
  /-- The scalars of the link. -/
  D : SixHarmonics

namespace Core

variable (K : Core)

/-- `G = .36 + β (T₀ - 5 ρ η)`. -/
noncomputable def G : ℝ := 0.36 + K.P.β * (K.T.T₀ - 5 * K.T.ρ * K.P.η)

/-- The coefficient of `1 - 18 w / z`. -/
noncomputable def H : ℝ :=
  K.P.β * ((K.T.L + 0.8 * K.T.A' * K.D.z + 4.8 * K.T.A' * (K.D.w + K.D.z / 18)
    + K.T.T₀ * spread K.D.x) / 18 + K.T.α * K.P.ρ₁) + 0.36 * spread K.D.x / 18

/-- `L₀ = β A'`. -/
noncomputable def L₀ : ℝ := K.P.β * K.T.A'

/-- `J_* = 18 β h₀`. -/
noncomputable def JStar : ℝ := 18 * K.P.β * K.T.h₀

/-- `L_c = 2 Y_c β a c`. -/
noncomputable def Lc : ℝ := 2 * K.T.Yc * K.P.β * K.T.a * K.T.c

/-- `W = 52.5 L₀ + 16 G + 5.4`. -/
noncomputable def W : ℝ := 52.5 * K.L₀ + 16 * K.G + 5.4

/-- `D_H = 26.25 L₀ + J_*`. -/
noncomputable def DH : ℝ := 26.25 * K.L₀ + K.JStar

/-- `D_- = (110 L₀ + 5 J_*) / 7`. -/
noncomputable def Dm : ℝ := (110 * K.L₀ + 5 * K.JStar) / 7

/-- `A_f = β (2 T ℓ - D_f ℓ² - Y_c c²) - 35 L₀ - D_-'`. -/
noncomputable def Af : ℝ :=
  K.P.β * (2 * K.T.Tf * K.T.ℓ - K.P.Df * K.T.ℓ ^ 2 - K.T.Yc * K.T.c ^ 2) - 35 * K.L₀ - K.P.Dm'

/-- `D₀ = G / C - L_c² v_* / (32 κ) - β c_D`. -/
noncomputable def D₀ : ℝ :=
  K.G / K.P.C - K.Lc ^ 2 * K.D.vStar / (32 * K.P.κ) - K.P.β * K.P.cD

/-- `r_φ = (28 G μ + L_c a_* / √s) / (2 W)`. -/
noncomputable def rφ : ℝ :=
  (28 * K.G * lengthMean K.D.x + K.Lc * lengthWeight K.D.s K.D.x / √K.D.s) / (2 * K.W)

/-- The constant term of the trace. -/
noncomputable def F₀ : ℝ :=
  K.T.α * K.P.ρ₀ - K.T.Ds / K.D.z - K.T.L / 18 - 3.5 * K.T.b₂
    - 0.8 * K.T.A' * (1 + 2 * K.D.z / 27)

/-- The coefficient of `m` in the trace. -/
noncomputable def F₁ : ℝ := 4.2 * K.T.A' + K.T.T₀ * (1 + K.D.z / 18)

/-- The projection cost. -/
noncomputable def projectionCost : ℝ :=
  K.D.R₀ * (max 0 (K.DH - K.D₀) / (18 * K.D.s) * (1 - K.D.vStar)
    + 0.015 * max 0 (K.P.DF - max K.D₀ K.DH) * K.D.Z₀ * K.D.vStar * (1 - K.D.vStar))

/-- The coefficient of the mean before its costs. -/
noncomputable def meanCoeff : ℝ :=
  -24 * K.H - 1.8 - 6 * K.G + 61.25 * K.L₀
    + K.P.β * (2 * K.T.c * (K.T.Pc * K.T.C₁ / K.T.Dp K.D.t - K.T.Yc * K.T.a)
      - 6.25 * K.T.c ^ 2 * (1 + K.T.r * K.D.w)
      + K.T.Pc ^ 2 * K.T.c ^ 2 * K.D.z * K.D.eStar / K.T.Dp K.D.t)

/-- `Q_2`. -/
noncomputable def Q₂ : ℝ :=
  2.4 - 10 * K.H + 8 * K.G + K.JStar + K.L₀ * (36.25 + 100 / 18 - 5 * K.D.x 0 / 3)
    - 4 / 11 * (1 - K.D.θ) * (9 + 8 * K.G + K.JStar + K.L₀ * Comparison.Wj 2)
    - (1.2 * K.G + 4 * K.JStar / 9 - 5 * K.L₀ / 9 + 14 / 9 * (K.Dm - K.P.Dm')) * K.D.θ

/-- `A_j = .18 (c_j - 22) - 16 G - 52.5 L₀ - 2 J_*`. -/
noncomputable def A (j : ℕ) : ℝ :=
  0.18 * (cDegree j - 22) - 16 * K.G - 52.5 * K.L₀ - 2 * K.JStar

/-- The terms of degree `j ≥ 4` before (E.Q) and before a bound for the contraction cost, which
enters as the function `cost`. -/
noncomputable def tail (cost : ℕ → ℝ) (j : ℕ) : ℝ :=
  (K.H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6) + 8 * K.G + K.JStar
      + K.L₀ * (36.25 + 100 / nuDegree j)) * K.D.q j
    - (0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24) + 8 * K.G
      + K.JStar + K.L₀ * Comparison.Wj j) * K.D.M j
    - 5 * K.L₀ * cost j

/-- The right-hand side of the core inequality. -/
noncomputable def sum (cost : ℕ → ℝ) : ℝ :=
  K.P.β * K.F₀ - 0.66
    + (0.852 + 0.308 * spreadGain K.D.x - 0.02 * K.D.z - K.P.β * K.F₁) * K.D.m
    + (K.H - 0.10 - 0.13 * (K.D.x 0 - 1)) * K.D.rOdd
    + (K.meanCoeff - K.P.κ * K.D.t * K.D.R₀ - K.P.σ - K.P.β * K.P.cE) * K.D.eStar
    - K.projectionCost - (K.P.Vc + K.P.β * K.P.cE + K.P.CZ) * (K.D.q 2 + K.D.U)
    + K.Q₂ * K.D.q 2 - 21 * K.G * lengthVariance K.D.x 1 * K.D.U
    + (∑' i : ℕ, K.tail cost (2 * i + 4))
    + ∑' i : ℕ, K.A (2 * i + 2) * K.D.N (2 * i + 2)

/-- The conditions on the constants of the core inequality. -/
structure Admissible {k : ℕ} (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) : Prop where
  /-- `β > 0`. -/
  β_pos : 0 < K.P.β
  /-- `σ > 0`. -/
  σ_pos : 0 < K.P.σ
  /-- `κ > 0`. -/
  κ_pos : 0 < K.P.κ
  /-- `r ≥ 2`. -/
  r_ge : 2 ≤ K.T.r
  /-- `a ≥ 0`. -/
  a_nonneg : 0 ≤ K.T.a
  /-- `c ≥ 0`. -/
  c_nonneg : 0 ≤ K.T.c
  /-- `a + b = 1`. -/
  add_eq : K.T.a + K.T.b = 1
  /-- `G > 0`. -/
  G_pos : 0 < K.G
  /-- `J_* ≥ 2.5 L₀`. -/
  L₀_le : 2.5 * K.L₀ ≤ K.JStar
  /-- `0 ≤ D_-'`. -/
  Dm'_nonneg : 0 ≤ K.P.Dm'
  /-- `D_-' ≤ D_-`. -/
  Dm'_le : K.P.Dm' ≤ K.Dm
  /-- `D_F ≥ D_H`. -/
  DH_le : K.DH ≤ K.P.DF
  /-- `D_p ≠ 0`. -/
  Dp_ne : K.T.Dp K.D.t ≠ 0
  /-- `C` satisfies (E.ID). -/
  C_moment : IsInverseMomentConstant K.D.s K.D.x K.P.C
  /-- `G / C ≥ L_c² v_* / (32 κ)`. -/
  paid : 0 ≤ K.G / K.P.C - K.Lc ^ 2 * K.D.vStar / (32 * K.P.κ)
  /-- The linear lower bound for the reciprocal. -/
  reciprocal : K.P.ρ₀ + K.P.ρ₁ * (1 - 18 * (K.D.w / K.D.z)) ≤ 1 / (1 + K.D.w - K.T.τ * K.D.z)
  /-- `D_f` bounds `H^{[r]}(fP)`. -/
  linear : IsLinearBound u K.T.r K.P.Df
  /-- `η ≥ 0`. -/
  η_nonneg : 0 ≤ K.P.η
  /-- `x_i p_i = η (1 - x_i)`. -/
  diag : ∀ i, K.D.x i * K.T.p i = K.P.η * (1 - K.D.x i)
  /-- The linear terms of the correction cancel. -/
  mix : K.P.η * (4.5 * (K.T.a * K.T.kZ + K.T.b) - 2 * K.T.a * (K.T.r - 1)) = 0
  /-- The bound for the cross term of `V` and the correction. -/
  cross : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, ∀ y : EuclideanSpace ℝ (Fin (k + 1)),
    10.5 * K.T.a * (K.T.r - 1) * (⟪normalizedHarmonic u ξ, y⟫ * ⟪corrMap u e K.T ξ, y⟫
        - ⟪normalizedHarmonic u ξ, corrMap u e K.T ξ⟫ * ‖y‖ ^ 2)
      ≤ K.P.cD * ⟪normalizedHarmonic u ξ, y⟫ ^ 2 + K.P.cE * ‖y‖ ^ 2
  /-- The quadratic form in the slopes is nonnegative. -/
  quad : ∃ Amin ω' : ℝ, 0 < Amin ∧ 0 ≤ ω' ∧
    (∀ i, Amin ≤ K.Af + 24.5 * K.P.β * K.T.ℓ * K.T.r * K.T.p i) ∧
    (1 + ω') * (K.P.β * K.T.ℓ * K.T.K₁ + K.P.Dm') ^ 2 / Amin
      ≤ K.P.DF - 26.25 * K.L₀ - K.P.Dm' ∧
    (K.T.p = 0 ∧ 0 ≤ K.P.CZ ∨
      0 < ω' ∧ (1 + 1 / ω') * (K.P.β * K.T.ℓ * K.T.KZ) ^ 2 * (4 * K.T.correction K.D.x / 21) / Amin
        ≤ K.P.CZ)
  /-- The variance cost is covered by `σ` and `V_c`. -/
  variance : ∃ Vφ : ℝ, 0 ≤ Vφ ∧ lengthVariance K.D.x K.rφ ≤ Vφ ∧
    (K.W * √Vφ + 2 * K.P.β * K.T.c * K.T.Yc * √(K.T.correction K.D.x / (7 * K.D.s))) ^ 2
      ≤ 4 * K.P.σ * K.P.Vc

end Core

end HarmonicMap
