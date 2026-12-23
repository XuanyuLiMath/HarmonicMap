# Plan II.3 — `comparison_sum_nonpos` and the CORE INEQUALITY for II.3, II.5, II.D

Paper: main.tex 1338–1675 (II.3), 2007–2288 (II.5.2–3), 3728–4177 (II.D). Nothing below was compiled; all formulas were checked numerically (§6).

## 0. Verdict

**The target is TRUE exactly as stated**, given the chapter lemmas it may use. No hypothesis is missing, no coefficient in `Defs/SixSphereComparison.lean` is wrong:
the difference of the two sides is an explicit sum of 19 nonnegative terms (§3), verified in exact arithmetic. Three practical remarks:

1. **One more dependency than PART2_PLAN says.** The term `.40 d G` in `Q_j` comes from (E.EM2) and `21·Var((φ-1)²) ≤ .40 d`, which is II.C.2 (`lengthVariance_le`, first item: `21·.018 = .378`).
   Add `public import HarmonicMap.SixSphere.LengthMoments` to `Comparison.lean` (no import cycle). The core inequality itself does not need II.C.
2. `reducedBilin_average` and `reducedBilin_matched` (`SixSphere/MatchedTest.lean`) are stated only for trace dimension `k`, not for a real `r`. II.3 needs `r = 7` and `r = 6` with `k ≥ 7` arbitrary.
   Use the general-`r` lemmas `reducedBilin_const`, `reducedBilin_self`, `reducedBilin_self_clm`, `reducedBilin_eq`, `reducedTrace_eq` (all in `Link/Array.lean`, `Link/ArrayLinear.lean`, `SixSphere/ArrayTrace.lean`); see T4.
3. `hk` is not used; rename it `_hk` if the linter complains (the glue passes it by position). Of `hu` only `hu.toIsSmoothLink` and `hu.harmonic` are used; stability enters through `htr`.

```lean
theorem comparison_sum_nonpos {k : ℕ} (hk : 7 ≤ k) {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    {T : TestCoeffs} (hT : T.IsPlain) (htr : 0 ≤ testTrace u e x T) {P : ComparisonParams} (hP : (Comparison.mk T P (sixHarmonics u x)).Admissible)
    (hDf : IsLinearBound u T.r P.Df) : (Comparison.mk T P (sixHarmonics u x)).sum ≤ 0
```

## 1. Notation

`𝔼 n = EuclideanSpace ℝ (Fin (n+1))`; `∫` is over the sphere of `𝔼 6` for `sphereMeasure`. `A = firstHarmonic u`, `V = normalizedHarmonic u = (√s)⁻¹ • A`, `ū = sphereAverage u`, `B = ‖ū‖²`, `E = linkEnergy u`,
`t = E - 6 > 0`, `s = firstHarmonicMass u > 0`, `D = sixHarmonics u x`, `d = spread x`, `X = x 0`, `φ = ‖V ξ‖`, `ζ = lengthDefect u = 1 - φ²`, `μ = lengthMean x = ∫ φ`.

| symbol | Lean | relation in units of `t` |
|---|---|---|
| `z, w, e, m` | `D.z = t/s`, `D.w = (1-s)/s`, `D.eStar = B/t`, `D.m = spread x / D.z` | `1/s = 1+w`, `w/z = (1-s)/t`, `t·e = B`, `t·m = s·d`, `m·w = d·w/z` |
| `R₀, Z₀` | `1 + 6 e`, `(t+6B)/s` | `t R₀ = t + 6B` |
| `n_j, M'_j, N'_j` | `degreeMass u j`, `weightedMass u j`, `weightedPair u j` | `D.q j = n_j/t`, `D.M j = M'_j/t`, `D.N j = N'_j/t` for `j ≠ 1` |
| `p, z_o` | `evenPart u`, `oddPart u` | `u = p + z_o`, `⟪p,z_o⟫ = 0`, `‖p‖²+‖z_o‖² = 1` on the sphere |
| `Q` | `angularDefect u x + 18 * cubicTail u` | |
| `R, J, L_A, U_A` | `currentDefect u`, `wedgeDefect u`, `currentLoss u`, `transposeExcess u` | |
| `p_A` | `wedgeMass u`; even part `evenWedgeMass u` (both contain `v = Aξ`, i.e. a factor `s` compared with `V`) | |
| `W₂, d₋` | `loweredWedgeMass u`, `loweredMass u 2` | |
| `PP, P1` | `evenContractionMass u = ∫⟪V,p⟫²`, `firstHarmonicMass (evenContraction u)` | |
| `ω` | `weightedEvenMean u = ∫ φ • (p - ū)` | |
| `V_Z` | `corrMap u e T := V.comp (sourceDiag e T.p)` (new def) | `V_Z e_i = p_i V e_i` |
| `f` | `f ξ = ⟪V ξ, ū⟫ = ⟪ξ, V.adjoint ū⟫` (paper `f_m`) | |
| `g_i, D_i, Z_i` | slopes: `g_i = ⟪V (e i), ū⟫`, `D_i = firstHarmonic (evenContraction u) (e i)`, `Z_i = 7∫⟪ξ,e i⟫⟪V_Z ξ, u ξ - ū⟫` | `‖f‖² = ∑g_i²/7`, `P1 = ∑D_i²/7`, `d₋ = ∑(D_i-g_i)²/7` |
| `Y_i` | `YV_i := ∫⟪u, V (e i)⟫²` replaces `x_i Y_i` (no target basis is needed) | |
| `T_p` | `∑ x_i p_i²` | paper's `T_p`, `T` |

Junk values: `B = 0` needs no case distinction in the core (all statements are for `ū` itself, not `e₀ = ū/|ū|`, except inside M1/M2). `q_2 = 0`: use `θ n_2 = n_2 - (11/4) M'_2` (`theta_mul`, plan II.B.3 D7), valid always.

## 2. The mathematical argument

Fix a test `T` with `a + b = 1` and a number `η ≥ 0` with `x_i p_i = η (1 - x_i)` for all `i` (`p = 0`: `η = 0`; `stressTest`: `η = .08 min(x_7,.16)`; `sevenTest τ`: `η = τ`). Then `∑ x_i p_i = 0`.
Also assume `η (4.5 (a k_Z + b) - 2a(r-1)) = 0` (true for both later tests, and trivially for `η = 0`). The field is `testField = L_a ξ + (c/√s) ū - χ₀ u - ℓ f u`, `L_a = a V + V_Z`, and `testMatrix = L_b = b V + k_Z V_Z`.

**Step 1 (exact trace).** Expand the quadratic form in the four arrays `Y_{L_a}+C_{L_b}`, `Y_ū`, `P = Y_u`, `Y_{f u}`. With `D_p = T.Dp t = H(P)`, `P_c = 6.25 r`, `Y_c = 6.25 (r-1)`:
* `H(P, Y_{L_a}+C_{L_b}) = √s C₁`, `H(Y_ū, P) = P_c B`, so the terms in `χ₀` add to `-(C₁ s + P_c c B)²/(D_p s)`;
* `H(P, Y_{fu}) = 0` (`∫|∇u|² ξ = 0`), `H(Y_ū, Y_{fu}) = P_c ∫ f⟪u,ū⟫ = P_c √s ‖f‖²`, `H(Y_{fu}) = 12.25 r ‖f‖² - (r-2)∫|∇u|² f²`;
* for linear `L, M`: `H(Y_L + C_M, Y_{fu}) = 12.25 r ∫f⟪u,L⟫ - 14 (r-1) ∫f⟪u-ū,L⟫ + 15.75 ∫f⟪u-ū,M⟫` (T5; no harmonic projections).
* `H(Y_{L_a}+C_{L_b}) = a²(12.25+.25(r-1)) + a²(r-1)(U_A+L_A-5.25p_A)/s + 4.5ab(6-L_A/s) + 2.25b²(E+2.5 t k_e) + diagSquare + 2a(r-1)∑p_iYV_i - 5ρη t k_e - 5.25(r-1)(wedge(L_a) - a² p_A/s)`,
  with `ρ = 2.25 b k_Z`, `wedge(L) = ∫(‖L ξ‖² - ⟪u,L ξ⟫²)`, `diagSquare = (1+.75r)T_p + (r-1)∑p_i²YV_i + 2.25k_Z²∑x_ip_i²G_i + (4.5k_Z-(r-1))∫currentPairing u V_Z V_Z`, `G_i = ∫‖conformalField u (e i)‖²`.
  (`∑G_i = E`, `∑x_iG_i = E + 2.5 t k_e`.)

**Step 2 (E.GD).** Insert both identities (E.D). All terms collect to `F₀, F₁, B_*` with the reciprocal `α/(1+w-τz)` exact (S1–S3). For the reciprocal we only use a linear lower bound `ρ₀ + ρ₁ (1 - 18 w/z)`; II.3 uses the tangent at `u₀`, II.5 and II.D the exact value.

**Step 3.** Add the (E.B1) functional `stressSum D` (its value, not its sign). `δ_φ` has total coefficient `G = .36 + β(T₀ - 5ρη)`. Apply (E.AP) to `Gδ_φ`, (E.PE) with factor `L₀`, (E.PD) with factor `J_*`, (E.EM2) with factor `G`.

**Step 4 (series).** Use `∫φ²‖p‖² = ∑_{even}(n_j - M'_j - 2N'_j)`, `∫φ²‖p-ū‖²` = the same `- B + 2N'_0`, `1 - 18w/z = r_o - 24e - 10q_2 + ∑_{j≥4 even}(λ_j-24)q_j`; split off degrees 0 and 2 (S6). `M'_0 = 0`, `contractionCost u 0 = 7‖f‖²`.

**Step 5 (mean).** `N'_0 = -⟪ū, ∫φ²(p-ū)⟫`; complete the square `φ² - 2r_φφ`; (E.PM), (E.ID), Young (M1–M3).

**Step 6 (degree two and projections).** (E.PE2), (E.CT), the quadratic form in `(g_i, D_i, Z_i)`, and (E.D1) (S7–S9).

## 3. The certificate (this is the whole bookkeeping)

With `rhs = stressSum D - β·testTrace/t` and `core` = left side of `core_comparison` (§4), exactly
`t·(rhs - core) = ∑ (coefficient)·(slack)`, all coefficients `≥ 0`, all slacks `≥ 0`:

| # | coefficient | slack | reason |
|---|---|---|---|
| 1 | `β α t` | `1/(1+w-τz) - ρ₀ - ρ₁(1-18w/z)` | hypothesis `reciprocal` |
| 2 | `G` | `t δ_φ - (Q + 8∫φ²‖p‖² - 14‖∫φ•p‖²)` | `angular_energy_estimates` .1 |
| 3 | `L₀` | `(31.25 evenWedge + .8 R)/s - PEsum + 26.25 PP` | `exterior_product_estimates` .3 |
| 4 | `J_*` | `J/(18s) - (∫φ²‖p-ū‖² - W₂ - d₋ - (PP - P1))` | … .9 |
| 5 | `β(r-1)a²` | `(p_A - evenWedge)/s` | F8a |
| 6 | `5.25β(r-1)` | `∫(‖V_Z‖²‖p‖² - ⟪V_Z,p⟫²)` | Cauchy–Schwarz |
| 7 | `β` | `10.5a(r-1)∫(‖p‖²⟪V,V_Z⟫ - ⟪V,p⟫⟪V_Z,p⟫) + c_D PP + c_E∫‖p‖²` | hypothesis `cross` |
| 8 | `2βa(r-1)` | `-∑p_iYV_i - η(s d - (1-x₆)(1-s))` | F7 |
| 9 | `(5/3)L₀` | `X n_2 - transposeMass u 2` | plan II.B.3 D5 |
| 10 | `J_* - 2.5L₀` | `(4/9)θn_2 - (2/7)d₋ - W₂` | … .5 |
| 11 | `D₋ - D₋'` | `(14/9)θn_2 - d₋` | … .6 (`4/3 ≤ 14/9`, `θn_2 ≥ 0`) |
| 12 | `βℓ²` | `D_f‖f‖² - (12.25r‖f‖² - (r-2)∫|∇u|²f²)` | `IsLinearBound` with `b = V.adjoint ū` |
| 13 | `βc²Y_c/s` | `s‖f‖² + (1-s)B - ∫⟪u,ū⟫²` | F9 |
| 14 | `14GB` | `1 - μ²` | M0 |
| 15 | `G` | `t(1.2θq_2 + 21 Var₁ U) - 14‖ω‖²` | `angular_inverse_estimates` .5 |
| 16 | `1` | `κtR₀B + L_c²v_*/(32κ)·CQ + σB + V_c t(q_2+U) - {L_c(j - B) + 28Gμ⟪ū,ω⟫ + W N'_0 + 2βcY_c j_Z}` | M3 |
| 17 | `G/C - L_c²v_*/(32κ)` | `C Q - PP` | … .2 second half |
| 18 | `1` | `(1/7)∑[(A_f + 24.5βℓr p_i)g_i² + 2g_i((βℓK₁+D₋')D_i + βℓK_Z Z_i)] + (D_F - 26.25L₀ - D₋')P1 + C_Z t(q_2+U)` | S8, F11 |
| 19 | `1` | `t·projectionCost - (D_F-D₀)P1 - (D_H-D₀)(PP-P1)` | S9 |

Here `Var₁ = lengthVariance x 1`, `j = ⟪∫⟪V,u⟫•u, ū⟫/√s`, `j_Z = ⟪∫⟪V_Z,u⟫•u, ū⟫/√s`, `PEsum` = the `tsum` of (E.PE).
Verified with random rational data for `p = 0` and `p ≠ 0` (`bookkeeping.py`, residual exactly 0 in 24 cases) and on true harmonic maps (`endtoend.py`).

## 4. THE CORE INEQUALITY (exact Lean statement)

New file `HarmonicMap/Defs/ComparisonCore.lean` (do NOT name it `SixSphere…`: the freeze check diffs `Defs/SixSphere*.lean`). Imports `Defs.SixSphereComparison`, `Defs.SixSphereExterior`, `Defs.ArrayPairing`. About 170 lines, definitions only.

```lean
/-- Constants of the core inequality. -/
structure CoreParams where
  (β ρ₀ ρ₁ σ κ C Dm' Df η cD cE DF CZ Vc : ℝ)     -- write one field per line with a docstring

namespace TestCoeffs
noncomputable def ρ (T : TestCoeffs) : ℝ := 2.25 * T.b * T.kZ
noncomputable def KZ (T : TestCoeffs) : ℝ := 14 - 1.75 * T.r + 15.75 * T.kZ
/-- `T_p = ∑ x_i p_i²`. -/
noncomputable def correction (T : TestCoeffs) (x : Fin 7 → ℝ) : ℝ := ∑ i, x i * T.p i ^ 2
end TestCoeffs

section Link  -- u : 𝔼 6 → 𝔼 k, e, x, T
noncomputable def corrMap (u) (e) (T : TestCoeffs) : 𝔼 6 →L[ℝ] 𝔼 k := (normalizedHarmonic u).comp (sourceDiag e T.p)
noncomputable def rotMap (u) (e) (T : TestCoeffs) : 𝔼 6 →L[ℝ] 𝔼 k := (normalizedHarmonic u).comp (sourceDiag e fun i => T.a + T.p i)
/-- The odd part of the exterior square of the rotation field; kept for (E.JW). -/
noncomputable def oddReserve (u e T) : ℝ := ∫ ξ, (‖rotMap u e T ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 - ⟪rotMap u e T ξ, oddPart u ξ⟫ ^ 2)
/-- The quadratic part of the diagonal correction in the trace. -/
noncomputable def diagSquare (u e x T) : ℝ :=
  (1 + 0.75 * T.r) * T.correction x + (T.r - 1) * ∑ i, T.p i ^ 2 * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2
    + 2.25 * T.kZ ^ 2 * ∑ i, x i * T.p i ^ 2 * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
    + (4.5 * T.kZ - (T.r - 1)) * ∫ ξ, currentPairing (d := 6) u (fun ζ => corrMap u e T ζ) (corrMap u e T) ξ
end Link

/-- The left side of (E.B1) without the `H_*` term. Copy it letter by letter from `third_harmonic_inequality`, with `D` for `sixHarmonics u x`, `D.x` for `x`. -/
noncomputable def stressSum (D : SixHarmonics) : ℝ :=
  -0.66 + (0.852 + 0.308 * spreadGain D.x - 0.02 * D.z) * D.m + 0.02 * spread D.x * (1 - 18 * (D.w / D.z))
    - (0.10 + 0.13 * (D.x 0 - 1)) * D.rOdd + 0.36 * D.deltaPhi
    + ∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
        + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
        + 0.18 * (cDegree (2 * i) - 22) * D.N (2 * i))

structure Core where (T : TestCoeffs) (P : CoreParams) (D : SixHarmonics)
namespace Core
variable (K : Core)
def G    := 0.36 + K.P.β * (K.T.T₀ - 5 * K.T.ρ * K.P.η)
def H    := K.P.β * ((K.T.L + 0.8 * K.T.A' * K.D.z + 4.8 * K.T.A' * (K.D.w + K.D.z / 18) + K.T.T₀ * spread K.D.x) / 18 + K.T.α * K.P.ρ₁) + 0.36 * spread K.D.x / 18
def L₀   := K.P.β * K.T.A'
def JStar := 18 * K.P.β * K.T.h₀
def Lc   := 2 * K.T.Yc * K.P.β * K.T.a * K.T.c
def W    := 52.5 * K.L₀ + 16 * K.G + 5.4
def DH   := 26.25 * K.L₀ + K.JStar
def Dm   := (110 * K.L₀ + 5 * K.JStar) / 7
def Af   := K.P.β * (2 * K.T.Tf * K.T.ℓ - K.P.Df * K.T.ℓ ^ 2 - K.T.Yc * K.T.c ^ 2) - 35 * K.L₀ - K.P.Dm'
def D₀   := K.G / K.P.C - K.Lc ^ 2 * K.D.vStar / (32 * K.P.κ) - K.P.β * K.P.cD
def rφ   := (28 * K.G * lengthMean K.D.x + K.Lc * lengthWeight K.D.s K.D.x / √K.D.s) / (2 * K.W)
def F₀   := K.T.α * K.P.ρ₀ - K.T.Ds / K.D.z - K.T.L / 18 - 3.5 * K.T.b₂ - 0.8 * K.T.A' * (1 + 2 * K.D.z / 27)
def F₁   := 4.2 * K.T.A' + K.T.T₀ * (1 + K.D.z / 18)
def projectionCost := K.D.R₀ * (max 0 (K.DH - K.D₀) / (18 * K.D.s) * (1 - K.D.vStar)
    + 0.015 * max 0 (K.P.DF - max K.D₀ K.DH) * K.D.Z₀ * K.D.vStar * (1 - K.D.vStar))
def meanCoeff := -24 * K.H - 1.8 - 6 * K.G + 61.25 * K.L₀ + K.P.β * (2 * K.T.c * (K.T.Pc * K.T.C₁ / K.T.Dp K.D.t - K.T.Yc * K.T.a)
    - 6.25 * K.T.c ^ 2 * (1 + K.T.r * K.D.w) + K.T.Pc ^ 2 * K.T.c ^ 2 * K.D.z * K.D.eStar / K.T.Dp K.D.t)
def Q₂   := 2.4 - 10 * K.H + 8 * K.G + K.JStar + K.L₀ * (36.25 + 100 / 18 - 5 * K.D.x 0 / 3) - 4 / 11 * (1 - K.D.θ) * (9 + 8 * K.G + K.JStar + K.L₀ * Comparison.Wj 2)
    - (1.2 * K.G + 4 * K.JStar / 9 - 5 * K.L₀ / 9 + 14 / 9 * (K.Dm - K.P.Dm')) * K.D.θ
def A (j : ℕ) := 0.18 * (cDegree j - 22) - 16 * K.G - 52.5 * K.L₀ - 2 * K.JStar
/-- Degree `j ≥ 4` BEFORE (E.Q) and before a bound for the contraction cost; `cost j` will be `contractionCost u j / t`. -/
def tail (cost : ℕ → ℝ) (j : ℕ) := (K.H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6) + 8 * K.G + K.JStar + K.L₀ * (36.25 + 100 / nuDegree j)) * K.D.q j
    - (0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24) + 8 * K.G + K.JStar + K.L₀ * Comparison.Wj j) * K.D.M j - 5 * K.L₀ * cost j
def sum (cost : ℕ → ℝ) := K.P.β * K.F₀ - 0.66 + (0.852 + 0.308 * spreadGain K.D.x - 0.02 * K.D.z - K.P.β * K.F₁) * K.D.m
    + (K.H - 0.10 - 0.13 * (K.D.x 0 - 1)) * K.D.rOdd + (K.meanCoeff - K.P.κ * K.D.t * K.D.R₀ - K.P.σ - K.P.β * K.P.cE) * K.D.eStar
    - K.projectionCost - (K.P.Vc + K.P.β * K.P.cE + K.P.CZ) * (K.D.q 2 + K.D.U) + K.Q₂ * K.D.q 2 - 21 * K.G * lengthVariance K.D.x 1 * K.D.U
    + (∑' i : ℕ, K.tail cost (2 * i + 4)) + ∑' i : ℕ, K.A (2 * i + 2) * K.D.N (2 * i + 2)
end Core                                                -- all are `noncomputable def … : ℝ`

/-- Hypotheses of the core inequality. -/
structure Core.Admissible (K : Core) (u : 𝔼 6 → 𝔼 k) (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) : Prop where
  β_pos : 0 < K.P.β
  σ_pos : 0 < K.P.σ
  κ_pos : 0 < K.P.κ
  r_ge : 2 ≤ K.T.r
  a_nonneg : 0 ≤ K.T.a
  c_nonneg : 0 ≤ K.T.c
  add_eq : K.T.a + K.T.b = 1
  G_pos : 0 < K.G
  L₀_le : 2.5 * K.L₀ ≤ K.JStar
  Dm'_nonneg : 0 ≤ K.P.Dm'
  Dm'_le : K.P.Dm' ≤ K.Dm
  DH_le : K.DH ≤ K.P.DF
  Dp_ne : K.T.Dp K.D.t ≠ 0
  C_moment : IsInverseMomentConstant K.D.s K.D.x K.P.C
  paid : 0 ≤ K.G / K.P.C - K.Lc ^ 2 * K.D.vStar / (32 * K.P.κ)
  reciprocal : K.P.ρ₀ + K.P.ρ₁ * (1 - 18 * (K.D.w / K.D.z)) ≤ 1 / (1 + K.D.w - K.T.τ * K.D.z)
  linear : IsLinearBound u K.T.r K.P.Df
  η_nonneg : 0 ≤ K.P.η
  diag : ∀ i, K.D.x i * K.T.p i = K.P.η * (1 - K.D.x i)
  mix : K.P.η * (4.5 * (K.T.a * K.T.kZ + K.T.b) - 2 * K.T.a * (K.T.r - 1)) = 0
  cross : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, ∀ y : 𝔼 k, 10.5 * K.T.a * (K.T.r - 1) * (⟪normalizedHarmonic u ξ, y⟫ * ⟪corrMap u e K.T ξ, y⟫
      - ⟪normalizedHarmonic u ξ, corrMap u e K.T ξ⟫ * ‖y‖ ^ 2) ≤ K.P.cD * ⟪normalizedHarmonic u ξ, y⟫ ^ 2 + K.P.cE * ‖y‖ ^ 2
  quad : ∃ Amin ω : ℝ, 0 < Amin ∧ 0 ≤ ω ∧ (∀ i, Amin ≤ K.Af + 24.5 * K.P.β * K.T.ℓ * K.T.r * K.T.p i)
      ∧ (1 + ω) * (K.P.β * K.T.ℓ * K.T.K₁ + K.P.Dm') ^ 2 / Amin ≤ K.P.DF - 26.25 * K.L₀ - K.P.Dm'
      ∧ (K.T.p = 0 ∧ 0 ≤ K.P.CZ ∨ 0 < ω ∧ (1 + 1 / ω) * (K.P.β * K.T.ℓ * K.T.KZ) ^ 2 * (4 * K.T.correction K.D.x / 21) / Amin ≤ K.P.CZ)
  variance : ∃ Vφ : ℝ, 0 ≤ Vφ ∧ lengthVariance K.D.x K.rφ ≤ Vφ
      ∧ (K.W * √Vφ + 2 * K.P.β * K.T.c * K.T.Yc * √(K.T.correction K.D.x / (7 * K.D.s))) ^ 2 ≤ 4 * K.P.σ * K.P.Vc
```

**Theorem** (`HarmonicMap/SixSphere/ComparisonCore.lean`):
```lean
theorem core_comparison {k : ℕ} {u : 𝔼 6 → 𝔼 k} (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hd : spread x ≤ 1.35) {T : TestCoeffs} {P : CoreParams} (hK : (Core.mk T P (sixHarmonics u x)).Admissible u e) :
    (Core.mk T P (sixHarmonics u x)).sum (fun j => contractionCost u j / (linkEnergy u - 6))
      + P.β * (5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T) / (linkEnergy u - 6)
      + P.β * P.η * (5 * T.ρ * (1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m)
          + 2 * T.a * (T.r - 1) * ((sixHarmonics u x).m - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
    ≤ stressSum (sixHarmonics u x) - P.β * testTrace u e x T / (linkEnergy u - 6)
```
No stability, no (E.1), no sign of `stressSum`. `hd` is needed only for `angular_inverse_estimates`.

Why this form serves three uses: (a) `stressSum` is not estimated, so II.3 and II.5 can use `third_harmonic_inequality`, and II.D its sharper form (§7.2); (b) the odd exterior square is kept (`oddReserve`), II.3 and II.5 drop it;
(c) degrees `≥ 4` are left with `M_j` and `contractionCost u j`, so II.3 uses `17/8` and II.5/II.D use (E.ZD) at `j = 4`; (d) `diagSquare` is exact, each later chapter bounds it with its own (E.AX); (e) `d_Z` is bounded with `4/21` and all of `p-ū`
(`C_Z (q_2+U)`), which avoids a projection and is smaller than the paper's `2/9`.

## 5. Lemmas

Items marked **[B1]**, **[B3]**, **[B45]** are planned in `plans/II.B.1.md`, `II.B.3.md`, `II.B.45.md`; they come earlier in the order of work. Grep for them first; if one was not exported, prove it here (size in brackets).

| used helper | where planned |
|---|---|
| `normalized_frame`: `⟪V e_i, V e_j⟫ = x_i δ_ij`, `0 ≤ x i`, `∑ x i = 7` | [B3] D3 = [B1] G2 = [B45] D1 (25) |
| `lengthDefect_eq`, `integral_lengthDefect_inner`, `quadraticOp`, `inner_quadraticOp`, `quadraticOp_symm`, `starProjection_quadraticOp_eq_zero` | [B1] G1, G3, D1, Q2, Q8 |
| `inner_bivector`; `∫ currentPairing u (A ·) A = 6 s - currentLoss u`; `transposeMass_le`; `theta_mul`; G2 `firstHarmonicMass h = harmonicComponentSq 6 1 h`; G3 `∫⟪V,p-ū⟫² = loweredMass u 2 + evenContractionMass u - firstHarmonicMass (evenContraction u)`; E7 classes of `evenPart` | [B3] F1, F5, D5, D7, G2, G3, E7 |
| `sphere_integral_comp_isometry`; B1 (`HasSum` of `n_j`, `λ_j n_j`, values at 0, 1); B2 (`∫‖p‖²`, `∫‖z_o‖²`); B3 (`∫‖p-ū‖² = ∫‖p‖² - B`); B4 (`tR₀`, `t U`, `tR₀v_*`); D2 (`lengthMean x = ∫‖V ξ‖`, `lengthVariance x r` as an integral of `‖V ξ‖`) | [B45] S1, B1–B4, D2 |

### Group T — `SixSphere/TestTrace.lean` (needs only existing files; imports `SixSphere/MatchedTest`, `SixSphere/MeanEnergy`). ~560 lines

**T1** (30) `theorem gradInner_homExt_clm (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (L : 𝔼 d →L[ℝ] 𝔼 k) {ξ} (hξ : ξ ∈ sphere 0 1) : gradInner (homExt u) (homExt fun ζ => L ζ) ξ = ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫`
— this is the block `htr` inside the proof of `integral_gradNormSq_inner_clm` (`Link/ArrayLinear.lean`); copy it.

**T2** (50) for `g : 𝔼 d`, `M : 𝔼 d →L[ℝ] 𝔼 k`:
`∫ ξ, ⟪ξ, g⟫ * (∑ i, ⟪conformalField u (single i 1) ξ, M (single i 1)⟫) = (d + 1) * ∫ ξ, ⟪ξ, g⟫ * ⟪u ξ - sphereAverage u, M ξ⟫`.
`sphere_integral_fderiv_homExt_apply` (`Sphere/FirstMoment.lean`) for the scalar `ζ ↦ ⟪ζ,g⟫ * ⟪u ζ, b⟫` in direction `a`: with `D_a⟨·,g⟩ = ⟪a,g⟫ - ⟪ξ,a⟫⟪ξ,g⟫` (`conformalField_clm`) get `∫⟪ξ,g⟫⟪Z_a,b⟫ = (d+1)∫⟪ξ,a⟫⟪ξ,g⟫⟪u,b⟫ - ⟪a,g⟫⟪ū,b⟫`.
Sum over `a = single i 1`, `b = M (single i 1)` (`sum_single_eq`, `Link/HomExtHessian.lean`): `(d+1)∫⟪ξ,g⟫⟪u,Mξ⟫ - ⟪ū, M g⟫`; and `⟪ū, M g⟫ = (d+1)∫⟪ξ,g⟫⟪ū,Mξ⟫` (`sphere_inner_moment` with `M.adjoint ū`).

**T3** (70) `(hu : IsSmoothLink d k u) (hharm)`: `∫ gradNormSq (homExt u) ξ * (⟪ξ,g⟫ * ⟪u ξ, L ξ⟫) = 2 * (d + 1) * ∫ ⟪ξ,g⟫ * ⟪u ξ - ū, L ξ⟫`.
`integral_gradInner_link` (`Link/Array.lean`) with the test function `ζ ↦ ⟪ζ,g⟫ • L ζ`. Pointwise `gradInner (homExt u) (homExt (⟪·,g⟫ • L)) ξ = ⟪ξ,g⟫ * (T1 sum) + ⟪conformalField u g ξ, L ξ⟫` (product rule as `d1` in the same proof; second term by
`gradInner_homExt_inner_right` applied to `ζ ↦ ⟪u ζ, w⟫`, `w = L ξ` fixed). First term: T2. Second: `sphere_integral_fderiv_homExt_apply` for `⟪u, L⟫` in direction `g` with `fderiv_homExt_inner`, `conformalField_clm` gives `∫⟪Z_g, L ξ⟫ = (d+1)∫⟪ξ,g⟫⟪u,Lξ⟫ - ⟪ū, L g⟫`.

**T4** (55) general-`r` version of `reducedBilin_average` (copy its proof with `(k:ℝ)` replaced by `r`): for all `r : ℝ`, `M`,
`reducedBilin r (hShift 6) u (fun _ => ū) 0 u M = 6.25 * r * B`, `reducedTrace r (hShift 6) u (fun _ => ū) 0 = 6.25 * (B + (r-1) * ∫⟪u,ū⟫²)`, `∀ L, reducedBilin r (hShift 6) u (fun _ => ū) 0 (fun ξ => L ξ) M = 6.25 * ((r-1) * ∫ ⟪u,ū⟫ * ⟪u, L ξ⟫)`.

**T5** with `fu := fun ζ : 𝔼 6 => ⟪ζ, g⟫ • u ζ` (smooth: `contDiffOn_homExt_clm (innerSL …)`, `.smul`), `h = hShift 6 = 25/4`:
* **T5a** (40) `reducedBilin r h u u 0 fu 0 = 0` (`reducedBilin_self`; `⟪u,fu⟫ = ⟪ξ,g⟫` on the sphere; `sphere_inner_mean_zero`, `integral_gradNormSq_mul_inner_eq_zero` from `SixSphere/MeanEnergy.lean`) and
  `reducedBilin r h u (fun _ => ū) 0 fu 0 = 6.25 * r * ∫ ⟪ξ,g⟫ * ⟪u ξ, ū⟫` (`reducedBilin_const`).
* **T5b** (90) `reducedBilin r h u (fun ζ => L ζ) M fu 0 = 12.25 * r * (∫⟪ξ,g⟫*⟪u,Lξ⟫) - 14 * (r-1) * (∫⟪ξ,g⟫*⟪u-ū,Lξ⟫) + 15.75 * ∫⟪ξ,g⟫*⟪u-ū,Mξ⟫`.
  `reducedBilin_eq`; first integral: `sphere_green_identity` + `laplacian_homExt_linear` give `(6+h)∫f⟪u,L⟫`; `scalarJacobiBilin`: `gradInner_homExt_inner_right` + `sphere_integral_fderiv_homExt_apply` give `6∫qf`, T3 gives the `|∇u|²` part;
  `currentPairing u fu M = ⟪ξ,g⟫ * ∑⟪conformalField u _, M _⟫` on the sphere (`inner_conformalField_eq_zero`), then T2; terms with `L := 0` vanish (`simp [currentPairing]`, `map_zero`, `conformalField` at `0`).
* **T5c** (50) `reducedTrace r h u fu 0 = 12.25 * r * (∫⟪ξ,g⟫²) - (r-2) * ∫ gradNormSq (homExt u) ξ * ⟪ξ,g⟫²`. `reducedTrace_eq`; `gradNormSq (homExt fu) = gradNormSq (homExt ⟪·,g⟫) + ⟪ξ,g⟫² gradNormSq (homExt u)` (`u ⊥ du`), `∫|∇f|² = 6∫f²` (`integral_gradNormSq_clm` pattern or green).

**T6** (100) expansion. With `La := rotMap u e T`, `Lb := testMatrix u e T`, `f ξ = ⟪normalizedHarmonic u ξ, ū⟫`, `χ := T.χ₀ (sixScalars u x)`:
```
testTrace u e x T = reducedTrace (d := 6) T.r (hShift 6) u (fun ζ => La ζ) Lb
  + T.c^2/s * (6.25*(B + (T.r-1)*∫⟪u,ū⟫²)) + 2*(T.c/√s)*(6.25*((T.r-1)*∫⟪u,ū⟫*⟪u,La ξ⟫))
  + χ^2*(6.25*T.r - (T.r-2)*E) - 2*χ*((12+0.25*T.r)/7*∑ i, ⟪A (e i), La (e i)⟫ + 13.5/7*∑ i, ⟪A (e i), Lb (e i)⟫ + T.c/√s*(6.25*T.r*B))
  + T.ℓ^2*(12.25*T.r*∫f² - (T.r-2)*∫|∇u|²f²)
  - 2*T.ℓ*(12.25*T.r*∫f⟪u,La⟫ - 14*(T.r-1)*∫f⟪u-ū,La⟫ + 15.75*∫f⟪u-ū,Lb⟫) - 2*T.ℓ*(T.c/√s)*(6.25*T.r*∫f⟪u,ū⟫)
```
`testField u e x T = fun ξ => ((La ξ + (c/√s) • ū) + (-χ) • u ξ) + (-ℓ) • (⟪ξ, V.adjoint ū⟫ • u ξ)` (`sub_eq_add_neg, add_smul`; `ContinuousLinearMap.adjoint_inner_right`), `Lb = ((Lb + (c/√s)•0) + (-χ)•0) + (-ℓ)•0`. Apply `reducedTrace_add_smul` three times and
`reducedBilin_add_smul_left` as in `first_test_nonneg` (`SixSphere/MatchedTest.lean`), then T4, T5, `reducedTrace_self`, `reducedBilin_self_clm` (or `arrayForms_six` .1), `reducedBilin_comm`.
**T6'** (25) if `a+b=1`, `∑ x_i p_i = 0`, `Dp t ≠ 0`: the `χ` line equals `-(T.C₁*s + T.Pc*T.c*B)^2/(T.Dp t * s)`. `⟪A e_i, La e_i⟫ = √s x_i (a+p_i)`; bracket `= √s C₁ + (c/√s)P_cB = χ·D_p`; `T.Dp t = 6.25 r - (r-2)E` (`ring`); `field_simp`.

**T7** (50) for all CLMs `L M`: `reducedTrace r h u (fun ζ => L ζ) M = (1+0.75*r)*(∑‖L (e i)‖²) + (r-1)*((∫‖L.adjoint (u ξ)‖²) - ∫ currentPairing u L L) - 5.25*(r-1)*(∫(‖Lξ‖² - ⟪u,Lξ⟫²)) + 4.5*(∫ currentPairing u L M) + 2.25*∑ i, ∑ j, ⟪M (e i), M (e j)⟫ * ∫⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫`.
`reducedTrace_eq` for `(L, M)` and for `(L, 0)`, subtract; `arrayForms_six` .2; `sum_inner_conformalField_adjoint`. (`1.75 + .75(r-1) = 1 + .75r`.)

### Group F — `SixSphere/TestFrame.lean` (after `normalized_frame`; F1–F11 mutually independent except as noted). ~685 lines

**F1** (35) `rotMap u e T = T.a • V + corrMap u e T`, `testMatrix u e T = T.b • V + T.kZ • corrMap u e T`, `corrMap u e T (e i) = T.p i • V (e i)`. `ext`, `sourceDiag`, `Finset.sum_add_distrib`, `e.sum_repr'`; `sourceDiag_apply_basis`.
**F2** (45) for multipliers `m n : Fin 7 → ℝ`: `⟪V (sourceDiag e m ξ), V (sourceDiag e n ξ)⟫ = ∑ i, m i * n i * (x i * ⟪ξ, e i⟫^2)`; hence `‖V ξ‖² ≤ x 0` on the sphere; `∑‖rotMap (e i)‖² = 7a² + correction x` when `∑ x_ip_i = 0`; `∫‖corrMap ξ‖² = correction x / 7` (`integral_normSq_clm`);
 Bessel: `∑ i, ⟪V (e i), y⟫^2 / x i ≤ ‖y‖^2` (`0 ≤ ‖y - ∑ (⟪V e_i,y⟫/x_i) • V e_i‖²`; terms with `x i = 0` are `0/0`).
**F3** (40) `∫ currentPairing u V V = 6 - currentLoss u / s`, `∫‖V.adjoint (u ξ)‖² = 1 + transposeExcess u / s`, `∫(‖Vξ‖² - ⟪u,Vξ⟫²) = wedgeMass u / s`. [B3] F5, F1; `V = (√s)⁻¹ • A`; `currentPairing` is quadratic under scaling (`simp [currentPairing, inner_smul_*]`).
**F4** (35) `∑ i, ∫‖conformalField u (e i) ξ‖² = E` and `∑ i, x i * ∫‖conformalField u (e i) ξ‖² = E + 2.5 * (t * D.kE)`. `conformalField_stress` for `a = e i` (`d = 6`), `∑⟪ξ,e_i⟫² = 1`, `∑ x_i⟪ξ,e_i⟫² = ‖Vξ‖² = 1 - lengthDefect u ξ`, `∑ x_i = 7`.
**F5** (45) `C(L,M) := ∫ currentPairing (d := 6) u (fun ζ => L ζ) M ξ` satisfies `C(aL+L', bM+M') = ab C(L,M) + a C(L,M') + b C(L',M) + C(L',M')` and `C(L,M) = C(M,L)` (`integral_currentPairing_comm`; `integrable_currentPairing`).
**F6** (95, needs T7, F1–F5) the formula of Step 1 for `reducedTrace … (rotMap) (testMatrix)` under `add_eq`-free hypotheses `diag`, `mix`:
```
reducedTrace (d := 6) T.r (hShift 6) u (fun ζ => rotMap u e T ζ) (testMatrix u e T)
 = T.a^2*(12.25+0.25*(T.r-1)) + T.a^2*(T.r-1)*(transposeExcess u + currentLoss u - 5.25*wedgeMass u)/s + 4.5*T.a*T.b*(6 - currentLoss u/s) + 2.25*T.b^2*(E + 2.5*(t*D.kE))
   + diagSquare u e x T + 2*T.a*(T.r-1)*(∑ i, T.p i * ∫⟪u,V (e i)⟫^2) - 5*T.ρ*η*(t*D.kE) - 5.25*(T.r-1)*((∫(‖rotMap ξ‖² - ⟪u,rotMap ξ⟫²)) - T.a^2*wedgeMass u/s)
```
 `mix` removes `C(V,V_Z)`: if `η = 0` then `x_i p_i = 0`, so `V_Z = 0` (`‖V_Z e_i‖² = x_i p_i² = 0`). `p_i x_i G_i = η(1-x_i)G_i`, F4. `∑⟪M e_i, M e_j⟫…` is diagonal by `normalized_frame`.
**F7** (80) `0 ≤ η`, `diag` ⟹ `η * (s * spread x - (1 - x 6) * (1 - s)) ≤ -∑ i, T.p i * ∫ ⟪u ξ, V (e i)⟫^2`. `η = 0`: `V_Z = 0`, both sides 0. `η > 0`: all `x i ≠ 0`. `⟪u,Ve_i⟫ = √s x_i⟪ξ,e_i⟫ + ⟪u - Aξ, Ve_i⟫`, orthogonal in `L²`
 (`sphere_integral_inner_mul_inner`), so `YV_i = s x_i²/7 + ρ_i`; `-p_iYV_i = η(x_i-1)(s x_i/7 + ρ_i/x_i)`; `∑x_i(x_i-1) = 7 spread x`; `(x_i-1)ρ_i/x_i ≥ -(1-x 6)ρ_i/x_i`, `x 6 ≤ 1`; `∑ρ_i/x_i ≤ ∫‖u-Aξ‖² = 1 - s` (F2 Bessel).
**F8a** (50) for every CLM `L`: `∫(‖Lξ‖² - ⟪u,Lξ⟫²) = (∫(‖Lξ‖²‖p‖² - ⟪p,Lξ⟫²)) + ∫(‖Lξ‖²‖z_o‖² - ⟪z_o,Lξ⟫²)`. The difference of integrands is `2‖L‖²⟪p,z_o⟫ - 2⟪p,L⟫⟪z_o,L⟫`, odd: `sphere_integral_eq_zero_of_odd` (the parities hold for all `ξ`, also off the sphere). `‖u‖ = 1`. Corollaries: `evenWedgeMass u ≤ wedgeMass u`.
**F8b** (45, needs F8a, F1) with `cross`:
`6.25*T.a^2*(T.r-1)*evenWedgeMass u/s + 5.25*(T.r-1)*oddReserve u e T - cD*evenContractionMass u - cE*∫‖p‖² ≤ 5.25*(T.r-1)*(∫(‖rotMap ξ‖² - ⟪u,rotMap ξ⟫²)) + T.a^2*(T.r-1)*wedgeMass u/s`. Expand `‖p∧(aV+V_Z)‖²`; `cross` at `y = p ξ`; Cauchy–Schwarz for `V_Z`.
**F9** (45) `∫⟪u,ū⟫² ≤ s * ∫⟪V ξ,ū⟫² + (1 - s) * B` and `∫⟪Vξ,ū⟫*⟪u ξ,ū⟫ = √s * ∫⟪Vξ,ū⟫²`. `u = Aξ + (u-Aξ)`, orthogonality, `⟪u-Aξ,ū⟫² ≤ B‖u-Aξ‖²`.
**F10** (80) slopes. With `g i := ⟪V (e i), ū⟫`, `Dv i := firstHarmonic (evenContraction u) (e i)`, `Zv i := 7*∫⟪ξ,e i⟫*⟪corrMap ξ, u ξ - ū⟫`:
 `∫f² = (∑ g i^2)/7`; `firstHarmonicMass (evenContraction u) = (∑ Dv i^2)/7 ≤ evenContractionMass u`; `loweredMass u 2 = (∑ (Dv i - g i)^2)/7`; `∫ f*⟪u,V⟫ = (∑ g i*Dv i)/7`; `∫ f*⟪u-ū,V⟫ = (∑ g i*(Dv i - g i))/7`; `∫ f*⟪u-ū,corrMap⟫ = (∑ g i*Zv i)/7`; `∫ f*⟪ū,corrMap⟫ = (∑ p_i g i^2)/7`.
 `f ξ = ∑ g i⟪ξ,e i⟫`; `firstHarmonic_apply` (factor 7); parity replaces `u` by `p` (F8a argument); `sphere_inner_moment`; Bessel: `sphere_bessel_one`; `loweredMass`: [B3] G3 with `∫⟪V,p-ū⟫² = PP - 2∫f⟪V,p⟫ + ∫f²`. Split into two lemmas.
**F11** (90) `(∑ Zv i^2)/7 ≤ 4/21 * T.correction x * ∫‖p ξ - ū‖²`. For `y = ∑ Zv i • e i`: `|y|² = 7∫⟪Φ, p-ū⟫`, `Φ ξ = ⟪ξ,y⟫ • corrMap ξ - (1/7) • corrMap y` (parity; `∫(p-ū) = 0`). `∫‖Φ‖² = (|y|² T_p + 2‖corrMap y‖²)/63 - ‖corrMap y‖²/49 ≤ (4/147) T_p |y|²`
 (`sphere_inner_sq_mul_inner_sq` summed over a target basis; `‖corrMap y‖² ≤ T_p|y|²`). `sq_integral_le_of_sq_le`. Then `|y|⁴ ≤ 49·(4/147)T_p|y|²∫‖p-ū‖²`.

### Group E — `SixSphere/EvenSeries.lean` (after [B1], [B3] E7, [B45] B1–B4). ~410 lines

**E1** (60, abstract, setting of `Analysis/QuadraticLadder.lean`) `Qop := quadraticOp m c`; `hP : ∀ Φ Ψ, HasSum (fun j => ⟪(H j).starProjection Φ, (H j).starProjection Ψ⟫) ⟪Φ, Ψ⟫`. For `g j := (H j).starProjection G`:
 `⟪Qop (g j), G⟫ = ⟪Qop (g j), g j⟫ + ⟪Qop (g j), g (j+2)⟫ + if 2 ≤ j then ⟪Qop (g j), g (j-2)⟫ else 0`. `HasSum.unique` of `hP (Qop (g j)) G` with a finite sum (`hasSum_sum_of_ne_finset_zero`, [B1] Q8).
**E2** (80, abstract) `HasSum (fun j => ⟪Qop (g j), g j⟫ + 2 * ⟪Qop (g j), g (j+2)⟫) ⟪Qop G, G⟫`. `⟪Qop G,G⟫ = ⟪G, Qop G⟫`, `hP G (Qop G)`, `⟪g j, (H j).starProjection (Qop G)⟫ = ⟪Qop (g j), G⟫` (symmetry, Q0), E1; `C j := ⟪Qop (g j), g (j+2)⟫` is summable
 (`|C j| ≤ ‖Qop‖(‖g j‖²+‖g (j+2)‖²)/2`), and `if 2 ≤ j then C (j-2) else 0` has the same sum (`hasSum_nat_add_iff' 2`). Instance for the sphere: `hasSum_inner_starProjection`, `sphere_harmonicLadder (e.norm_eq_one i)`.
**E3** (60) `HasSum (fun i : ℕ => weightedMass u (2*i) + 2 * weightedPair u (2*i)) (∫ ξ, lengthDefect u ξ * ‖evenPart u ξ‖^2)` and `∫‖V‖²‖p‖² = ∫‖p‖² - (that)`. E2 for the classes of `evenPart u · α`, sum over `α`, [B1] G1, G3; odd terms vanish ([B3] E7); restrict `HasSum` to even indices (`Function.Injective.hasSum_iff`).
**E4** (45) `weightedMass u 0 = 0`; `∫ lengthDefect u ξ * ⟪evenPart u ξ, ū⟫ = weightedPair u 0`; `∫‖V‖²‖p-ū‖² = ∫‖V‖²‖p‖² - B + 2*weightedPair u 0`; `contractionCost u 0 = 7 * ∫⟪Vξ,ū⟫²`. `harmonicPart u 0 =ᵐ ū` (`exists_harmonicProj_zero` applied to `g` and to `1`), `∫ζ = 0`, E1 with `j = 0`.
 Contraction cost: `transposeMass u 0 = 7∫f²`, `raisedMass u 0 = ∫f²`, `5/4·7 - 7/4 = 7`.
**E5** (75) `1 - 18*(D.w/D.z) = D.rOdd - 24*D.eStar - 10*D.q 2 + ∑' i, (sphericalEigenvalue 6 (2*i+4) - 24) * D.q (2*i+4)`, and the four families summable. [B45] B1: `HasSum ((λ_j-24) q'_j)` with `q'_1 = 0` has value `(E - 6s - 24(1-s))/t = 1 - 18(1-s)/t`; `tsum_even_add_odd` (Mathlib, `Topology/Algebra/InfiniteSum/NatInt.lean`; it is generated by `to_additive`,
 so grep for `tprod_even_mul_odd`), `hasSum_nat_add_iff'` to shift; `λ_3 = 24`. (If II.B.2 proves it, reuse.)
**E6** (90) summability for `n i := degreeMass u (2*i)`: of `n i`, `λ_{2i} n i`, `λ_{2i} * weightedMass u (2*i)`, `λ_{2i} * weightedPair u (2*i)`, `cDegree (2*i) * weightedPair u (2*i)`, the same without `λ`, and `contractionCost u (2*i)`. Pointwise `|lengthDefect u ξ| ≤ 1 + x 0`, so `|weightedMass u j| ≤ (1+x 0) n_j`,
 `|weightedPair u j| ≤ (1+x 0)(n_j + n_{j+2})/2`; `λ_j ≤ λ_{j+2}`, `|c_j| ≤ 2λ_j + 8`; `0 ≤ contractionCost u (2i+4) ≤ 17/8 x₀ n` (`exterior_product_estimates` .8; nonnegative because every coefficient is `≥ 0` for `j ≥ 1`), `summable_nat_add_iff 2`. `Summable.of_norm_bounded`.

### Group M — `SixSphere/MeanCoupling.lean` (after [B45], E4). ~225 lines

**M0** (25) `0 ≤ μ ≤ 1` for `μ = lengthMean x = ∫‖Vξ‖` (`(∫φ)² ≤ ∫φ² = 1`); `∫ ‖Vξ‖ • p ξ = μ • ū + weightedEvenMean u`; `0 ≤ lengthVariance x r`; `∫⟪corrMap ξ, u ξ⟫ = 0 = ∫⟪corrMap ξ, z_o ξ⟫` (`integral_inner_clm`, `∑x_ip_i = 0`, parity).
**M1** (60) with `Π := ∫‖p-ū‖²`, `a* := lengthWeight s x`, `Q := angularDefect u x + 18 * cubicTail u`: `⟪ū, jV - √s • ū - a* • weightedEvenMean u⟫^2 ≤ B * Π * (s * C * Q)`, `jV := ∫⟪V ξ,u ξ⟫ • u ξ`.
 `ū = 0`: trivial. Else `angular_inverse_estimates` .3 with `e₀ = ‖ū‖⁻¹ • ū`, `a = a*`; multiply by `B`; `∫‖p‖² - ‖ū‖² = Π`; `‖a*V - weightedOdd‖ = ‖weightedOdd - a*V‖`; .2 first half; drop the square.
 Also `⟪ū, ∫⟪corrMap ξ,u ξ⟫ • u ξ⟫^2 ≤ B * Π * (T.correction x / 7)`: conjunct .4 with `L = corrMap`, M0, `‖z_o‖ ≤ 1`, F2.
**M2** (80) for every `ρ' : ℝ`: `(2ρ' ⟪ū, weightedEvenMean u⟫ + weightedPair u 0)^2 ≤ lengthVariance x ρ' * (B * Π)`. `weightedPair u 0 = ∫(1-φ²)⟪p-ū,ū⟫` (E4, `∫ζ = 0`), so the bracket is `-∫((φ-ρ')² - c)⟪p-ū,ū⟫`, `c = ∫(φ-ρ')²` (`∫(p-ū) = 0`);
 `sq_integral_le_of_sq_le`; variance as in [B45] D2.
**M3** (60, needs M1, M2, S10) slack 16: for `K = Core.mk T P D`, `hK.variance`, `hK.κ_pos`, `hK.σ_pos`:
```
K.Lc*(⟪jV,ū⟫/√s - B) + 28*K.G*μ*⟪ū,ω⟫ + K.W*weightedPair u 0 + 2*β*c*Yc*(⟪jZ,ū⟫/√s) ≤ κ*t*D.R₀*B + K.Lc^2*D.vStar/(32*κ)*(C*Q) + σ*B + Vc*Π
```
 `28Gμ + L_c a*/√s = 2 W rφ`, `W > 0`. First Young: `X₁ = (L_c/√s)⟪…⟫`, `X₁² ≤ (2κtR₀B)·(L_c²CQΠ/(2κtR₀))`, then `Π = t(q_2+U) ≤ t R₀ v_*/8` (`8(q_2+U) ≤ 8q_2+30U`). Second: `X₂² ≤ (W√Vφ + 2βcY_c√(T_p/(7s)))² BΠ ≤ 4σV_c BΠ`, `X₂ ≤ σB + V_cΠ`.

### Group S — `SixSphere/CoreScalar.lean` (real numbers only; all independent; start immediately). ~410 lines

Every item was verified as an exact rational identity (`levels.py`). `w := (1-s)/s`, `z := t/s`. For the `ring` steps unfold `TestCoeffs` definitions, substitute `b = 1 - a`, clear with `field_simp`.
* **S1** (35) `T.C₁^2*s/(T.Dp t*t) - (13.5+0.25*(T.r-6)*T.a^2)/t = T.α/(1+w-T.τ*z) - T.Ds/z - (13.5+0.25*(T.r-6)*T.a^2)*(w/z)`. First show `1+w-T.τ*z = T.Dp t/(T.Dc*s)`; `T.Dc > 0` from `r ≥ 2`.
* **S2** (60) with `m = d/z`, `dφ = 1 + m/s - kE` and the two equations (E.D) as in the Lean conjuncts (`R = …`, `LA = s*t*kE - s*t + J`): if `W0 = a²(12.25+.25(r-1)) + a²(r-1)(UA+LA-5.25pA)/s + 4.5ab(6-LA/s) + 2.25b²(6+t+2.5(t*kE))` then
  `-W0/t + C₁²s/(Dp*t) = α/(1+w-τz) - Ds/z - L*(w/z) - 3.5*b₂ - T₀*(m*(1+w) - dφ) - A'*(0.8*(1+w+6*z*(w/z)^2) + 4.2*m) + (A'*(31.25*pA+0.8*R) + h₀*J)/(s*t)`. Eliminate `UA` and `LA` first (they occur linearly), then S1, then `ring`.
* **S3** (45) right side of S2 `= F₀ - F₁*m + BS*(1-18*(w/z)) + T₀*dφ + (…)/(s*t) + α*(1/(1+w-τz) - ρ₀ - ρ₁*(1-18*(w/z)))`, `BS = (L+0.8A'z+4.8A'(w+z/18)+T₀d)/18 + αρ₁`, `F₀, F₁` as in `Core`. Uses `m*w = d*(w/z)`, `w = z*(w/z)`.
* **S3a** (20, for II.3) `0 ≤ u₀ < 1`, `T.δz = T.τ - 1/18`, `1+w-τz > 0`: `(1-2u₀+δz*z)/(1-u₀)^2 + z/(18*(1-u₀)^2)*(1-18*(w/z)) ≤ 1/(1+w-τz)`. The left side is `(1-2u₀+y)/(1-u₀)²`, `y = τz-w`; `(1-u₀)² - (1-2u₀+y)(1-y) = (y-u₀)²`.
* **S3b** (20, for II.5, II.D) equality for `ρ₀ = 1/(1-δz*z)`, `ρ₁ = t/(1-τ*t)/(18*(1-δz*z))`.
* **S4** (15) `12.25r(a(F+P)+U+Z) - 14(r-1)(aP+Z) + 15.75(bP+k_Z Z) + cP_cF = T_f F + K₁(F+P) + 12.25 r U + K_Z Z` (`F = ∫f²`, `P = ∫f⟪u-ū,V⟫`, `U = ∫f⟪ū,V_Z⟫`, `Z = ∫f⟪u-ū,V_Z⟫`), `ring`.
* **S5** (35) from F9: `(C₁s+P_ccB)²/(D_ps) - C₁²s/D_p - c²/s·6.25(B+(r-1)YB) - 2c·6.25(r-1)(a j + j_Z) ≥ t e (2c(P_cC₁/D_p) - 6.25c²(1+rw) + P_c²c²z e/D_p) - Y_cc²F - 2cY_c(a j + j_Z)`; the difference is `(c²Y_c/s)·`slack 13.
* **S6** (55)
  ```lean
  theorem tsum_split_degrees {f₁ f₂ f₃ f₄ g a : ℕ → ℝ} (h₁ : Summable f₁) (h₂ : Summable f₂) (h₃ : Summable f₃) (h₄ : Summable f₄) (ha : Summable a) {c₂ c₃ c₄ : ℝ}
      (h : ∀ i, f₁ i + c₂ * f₂ i + c₃ * f₃ i + c₄ * f₄ i = g i + a i) :
      (∑' i, f₁ i) + c₂ * (∑' i, f₂ i) + c₃ * (∑' i, f₃ i) + c₄ * (∑' i, f₄ i) = g 0 + g 1 + a 0 + (∑' i, g (i + 2)) + ∑' i, a (i + 1)
  ```
  Use: `f₁` = `t ×` the summand of `stressSum`, `f₂` = summand of (E.PE), `f₃ i = n - M' - 2N'`, `f₄ i = (λ-24)n` at degree `2i`, `c₂ = L₀`, `c₃ = 8G+J_*`, `c₄ = H`, `g i = t * K.tail cost (2*i)`, `a i = K.A (2*i) * weightedPair u (2*i)`; the hypothesis is `ring` after unfolding `sphericalEigenvalue, cDegree, nuDegree, Wj`.
  With the correction `J_*(-B+2N'_0)` the terms at `i = 0` are `(-24H - 1.8 + 8G + 61.25L₀)B - 35L₀‖f‖² - W N'_0`.
* **S7** (30) `D₂ = 5/18 U' + 11/18 d₊ + 28/9 d₋` (= `contractionCost u 2`, `norm_num`), `9(W₂+d₋) = 2θn + U' + 7d₋ - 11d₊`, `U' ≤ Xn`, `W₂ ≤ 4/9 θn - 2/7 d₋`, `d₋ ≤ 4/3 θn`, `0 ≤ θn`, `0 ≤ L₀`, `2.5L₀ ≤ J`, `0 ≤ Dm' ≤ Dm = (110L₀+5J)/7` ⟹
  `5L₀D₂ + J(W₂+d₋) ≤ (5/3 L₀X + (4/9 J - 5/9 L₀)θ + 14/9(Dm-Dm')θ) n + Dm' d₋`. `nlinarith` with the three products of slacks 9–11 (it is `linarith` after `mul_nonneg`).
* **S8** (45) for `g D Z : Fin 7 → ℝ`, `hK.quad`, `(∑Z²)/7 ≤ 4/21 T_p Π`: `0 ≤ (1/7)∑[(Af+24.5βℓr p_i)g_i² + 2g_i(k₁D_i + k₂Z_i)] + (DF-26.25L₀-Dm')(∑D²)/7 + CZ Π`. Per coordinate `Amin g² + 2g y ≥ -y²/Amin`, `(k₁D+k₂Z)² ≤ (1+ω)k₁²D² + (1+1/ω)k₂²Z²` (`ω > 0`); case `p = 0`: `Z = 0`, `ω ≥ 0`.
* **S9** (35) `0 ≤ P1`, `P1 ≤ PP`, `DH ≤ DF`, `PP ≤ t R₀(1-v)/(18s)`, `P1 ≤ t·0.015 Z₀R₀v(1-v)` ⟹ `(DF-D₀)P1 + (DH-D₀)(PP-P1) ≤ t * projectionCost`. `rcases le_total D₀ DH`: left side `(DH-D₀)PP + (DF-DH)P1`, resp. `≤ max 0 (DF-D₀)·P1`.
* **S10** (15) `X^2 ≤ P*Q → 0 ≤ P → 0 ≤ Q → X ≤ (P+Q)/2`. `(abs_le_of_sq_le_sq' _ _).2`, from `P*Q ≤ ((P+Q)/2)^2`.

### Group C — `SixSphere/ComparisonCore.lean` (the core). ~380 lines

**C0** (50) units: from `hs, ht`: the relations of §1, `D.θ * n_2 = n_2 - 11/4 * M'_2`, `t*D.deltaPhi = t + t*D.m/s - t*D.kE`, `0 < D.z`, `D.x = x`, `D.s = s`, … (`rfl` or `field_simp`).
**C1** (110; T6, T6', F6–F10, S1–S5) lower bound for `-β·testTrace`:
```
t*β*(F₀ - F₁*m + BS*(1-18*(w/z)) + T₀*dφ) + L₀*(31.25*evenWedgeMass u + 0.8*currentDefect u)/s + J_*/18*wedgeDefect u/s
 + β*(5.25*(r-1)*oddReserve - cD*PP - cE*∫‖p‖² - diagSquare) + t*β*η*(5*ρ*((1+(1+w)*m) - dφ) + 2*a*(r-1)*(m - (1-x 6)*(w/z)))
 + B*β*(2*c*(Pc*C₁/Dp) - 6.25*c^2*(1+r*w) + Pc^2*c^2*z*e/Dp) - β*Yc*c^2*∫f² - Lc*(⟪jV,ū⟫/√s) - 2*β*c*Yc*(⟪jZ,ū⟫/√s)
 + β*((2*Tf*ℓ - Df*ℓ^2)*∑g²/7 + 2*ℓ*K₁*∑g D/7 + 24.5*ℓ*r*∑p g²/7 + 2*ℓ*KZ*∑g Z/7)   ≤  -β * testTrace u e x T
```
 (`t k_e = t(1+m/s-dφ)`, `t·m·s⁻¹ = d`.) Prove it as `linarith` from the products `β·(…)` of the cited lemmas; keep each integral as one variable (`generalize`/`set`) before `ring_nf`.
**C2** (110; the II.B lemmas, E3–E6, S6, M0, M3) adds `t*stressSum D`: collect `t*dφ` with coefficient `G`, `1-18w/z` with coefficient `H`, use slacks 2, 3, 4, 14, 15, 16, 17 and S6. Result: everything except degree two, the quadratic form and the projections is in final form.
**C3** = `core_comparison` (110; S7, S8, S9, C0). Multiply the goal by `t` (`div_le_iff₀`), unfold `Core.sum`, `meanCoeff`, `Q₂`; `linarith` with the remaining slacks. The table of §3 gives every multiplier.

### Group R — `SixSphere/Comparison.lean` (target). ~255 lines

Put `P' : CoreParams := ⟨P.β, (1-2*P.u₀+T.δz*D.z)/(1-P.u₀)^2, D.z/(18*(1-P.u₀)^2), P.σ, P.κ, P.C, P.Dm', P.Df, 0, 0, 0, K.DF, 0, K.Vc⟩`, `K = Comparison.mk T P D`, `K' = Core.mk T P' D`.
**R1** (35) `K'.G = K.G`, `H, L₀, JStar, Lc, W, DH, Dm, Af, D₀, rφ, F₀, F₁, projectionCost, meanCoeff, Q₂, A` agree: `simp [Core.…, Comparison.…]`, `ring`.
**R2** (80) `K'.Admissible u e`: `r ∈ {6,7}`; `t < 4/3` from `h1.r_lt`, `B ≥ 0` (`(t+6)/(1-B) < 22/3`, `1-B > 0` since `s > .759`), so `Dp t = 13.75-5t` or `13.5-4t` is `> 0`; `a ≥ 0`: `L₀_le` with `β > 0` gives `h₀ ≥ 0`, so `4.5ab ≥ .52(r-1)a²`; if `a < 0` then `b = 1-a > 0` and `ab < 0`;
 `reciprocal`: S3a; `cross`: `corrMap = 0` as `T.p = 0`; `quad`: `Amin = K.Af`, `ω = 0`, left disjunct, equality; `variance`: `Vφ = P.Vφ`, `correction = 0`, `(W√Vφ)² = 4σV_c`.
**R3** (80) `K.sum ≤ K'.sum (fun j => contractionCost u j / t)`: termwise `K.Q j * q_j ≤ K'.tail cost j - 0.40*spread x*K.G*q_j` for `j = 2i+4`: `degree_coupling` .2, coefficient `.27λ_j + 5.22 + 8G + J_* + L₀Wj ≥ 0`, `contractionCost ≤ 17/8 x₀ n_j`; `21*lengthVariance x 1 ≤ .40*spread x` (`lengthVariance_le` .1 with `r = 1`);
 `U = ∑' q_{2i+4}`; `Summable.tsum_le_tsum`, E6.
**R4** (60) target: `core_comparison`; `stressSum D ≤ 0` from `third_harmonic_inequality` (`0 ≤ m`, `0 ≤ pairAverage …` as `x ≥ 0`); `-β·testTrace/t ≤ 0` from `htr`; `diagSquare = 0` (`T.p = 0`), `0 ≤ oddReserve`; `η = 0`. `hd := h1.spread_lt.le`.

**Order.** Parallel from the start: S, T, Defs. After II.B: F, E, M in parallel. Then C, then R. **Total: 53 lemmas, about 3,100 lines** (Defs 170, T 560, F 685, E 410, M 225, S 410, C 380, R 255; PART2_PLAN said 2,000–2,600, without the diagonal correction in every lemma).

## 6. Numerical checks

Scripts in `p2/py/II.3/` (fractions unless "float"):
* `bookkeeping.py`: the certificate of §3 with random rational data for ALL link quantities subject only to the exact identities ((E.D), Parseval, `∑G_i`, `∑x_iG_i`); `p = 0` and `p ≠ 0`, `r = 6, 7`, 24 cases: residual exactly 0.
* `levels.py`: S1–S8 separately, 40 random cases each (S2, S3, S6 also with non-integer `r`): exact.
* `c1_check.py`: C1 exactly as typed above: `-β·testTrace -` (its left side) `=` slacks 1, 5, 6, 7, 8, 12, 13 with the coefficients of §3; residual 0 in 30 cases.
* `m_s_checks.py` (float, 200,000 samples): S3a, S8, S9, the sign of the coefficient of `M_j` (`≥ 15`), `Dp ≥ 7.08` at `t = 4/3`, `a ≥ 0` in R2.
* `poly_linear.py`: T2, the Green identities and T5b exactly for random polynomial maps (with `|∇u|²u` replaced by `-Δu`, the only use of the equation there); the variance formula and constant `4/21` of F11.
* `slopes.py`: F7, F8a, F9, F10 (including `loweredMass u 2 = ∑(D_i-g_i)²/7` against the exact harmonic projection), F11, E3, E4 for random polynomial maps: exact.
* `hmaps.py`, `trace_test.py` (float): three genuine non-isometric harmonic maps `S⁶ → S^k` (equivariant ODE solutions; `E = 6.2493, 6.25000, 7.2249`; `B > 0`, zero axes, even and odd parts). `testTrace` computed from the DEFINITION `reducedTrace` (finite differences, sum over columns minus `k-r` scalar forms)
  against T6+T7: agreement `1e-7` (map 1, 3), `5e-5` (map 2, discretization), for `r = 6, 7` and `p ≠ 0`.
* `core_eval.py`, `core_full.py`, `endtoend.py` (float): on these maps `t(rhs - core)` equals the sum of the slacks to 9 digits (`.004796403`, `.530675375`, …) and every slack is `≥ -1e-15`; also (E.B1), (E.PE), (E.ID), (E.D), (E.INV), Parseval and the even series.
* `uses.py`: constants of §7 and the pointwise hypothesis `cross` on 60,000 random points.
No constant of lines 1338–1675 fails.

| inequality at its worst point | margin |
|---|---|
| `21·.018 ≤ .40` | `.378` |
| `14/9` instead of `4/3` in slack 11 | not sharp, kept because `Q₂` contains `14/9` |
| II.5: `Amin/β = 38.4824 ≥ 38.4`; `D_F/β = 16.2881 ≤ 16.3`; `C_Z/β = .0774`; charge on `q` `.8104β ≤ .84β` | `.08`, `.012`, –, `.03` |
| II.5: `cross` with `(1.25, .685)`: sampled maximum `.423`; proof bound `.429+.255 = .684` | `.001` in the proof |
| II.D: `Amin/β = 32.759 ≥ 32.75`, `33.376 ≥ 33.37`; `D_F = 10.168, 10.147`; `C_Z = .0867, .0874` | `.009`, `.006` |
| II.D: constants `1.8098 < 1.811`, `1.9005 < 1.904`; charge on `(q, U)`: `(.874, .771) ≤ .92` | `.0012`, `.0035`, `.046` |
| II.D: `cross` with `c_E = .513/β`: sampled `.336, .492` | `.021` |

## 7. What remains for II.5 and II.D after the core

Shared lemmas (put them in one file `SixSphere/CoreUses.lean`):
* **(E.AX)** `‖b‖ = 1 → 8 - 2*‖A b‖^2 - 8*(√B + √(4*degreeMass u 2/3))^2 ≤ 7*∫ gradNormSq (homExt u) ξ * ⟪ξ,b⟫^2` (checked on maps 1 and 3), and `IsLinearBound u r Df` from it by scaling (`12.25r - (r-2)·7∫|∇u|²⟪ξ,b⟫² ≤ Df`). II.4 also needs `IsLinearBound u 7 77.6` (with (E.A6)).
* **diagSquare bound**, for `4.5k_Z ≥ r-1`, `diag`: `diagSquare u e x T ≤ ∑ x_ip_i²[(1+.75r) + (r-1)(s x_i/7 + 1 - s) + 2.25k_Z²G_i + (4.5k_Z-(r-1))(-s x_i/7 + 7/8 (t+6B))]`: `integral_currentPairing_clm_bounds` (upper bound; the square of the trace vanishes), `j+5 ≤ (7/8)(λ_j-6)` for `j ≥ 2`;
  `G_i = E/2 - (5/2)∫|∇u|²⟪ξ,e_i⟫²` (`conformalField_stress`) and (E.AX) bound `G_i`.
* absorption of the even series (E.26), with (E.ZD) at `j = 4` (from `tail`: `contractionCost u 4 ≤ (.20X+5.90θ₄)n_4`, `M_4 = (8/15)(1-θ₄)q_4`), shared with II.4.

**7.1 II.5** (`T = stressTest x`, `r = 7`). Parameters: `β = .28` then `.39`; `ρ₀, ρ₁` exact (S3b); `σ = 5, 7`; `κ = 24β`; `C = .082`; `Dm' = 3β`; `Df = 70`; `η = .08·min(x₆,.16)`; `cD = 1.25`; `cE = .685`; `DF = 16.3β`; `CZ = .0774β`; `Amin = 38.4β`, `ω = 1/10`; `Vφ = .017 d`; `Vc = (W√Vφ+75βc√(T_p/(7s)))²/(4σ)`.
To do: (1) `Admissible`: `mix` (`4.5(.56·79/42+.44) = 6.72`), `diag` (if `x₆ = 0` then `η = 0` and all `p_i = 0`), (E.18), `cross` from `⟪V,V_Z⟫ = ηζ` and `35.28·.0128·.95 + 35.28²·.001024/5 < .685`; (2) `stressSum ≤ -.308 m(3-2A_*)²/3·H_*` from `third_harmonic_inequality`, `H_* ≥ R/9`, `R ≥ 1.75δ`;
(3) `w/z ≤ 1/18+5q/9+4e/3` (E5 with nonnegative series) and the diagonal gain `βδ(.714+.655m)`; (4) even degrees; (5) the scalar conclusion of II.5.4 and the trace inequality of II.5.1.

**7.2 II.D** (`T = sevenTest τ x`, `r = 6`). Parameters I/II: `β = .425/.48`; exact reciprocal; `σ = 5.8`; `κ = 11.8/14`; `C = .078/.074`; `Dm' = .90/.72·Dm`; `Df = 58.25`; `η = τ`; `cD = .38/β, .19/β`; `cE = .513/β`; `DF = 10.17/10.15`; `CZ = .0868/.0875`; `Amin = 32.75β/33.37β`, `ω = 1/10`; `Vφ = .0136 d`.
`σ = 5.8` leaves `.2e` for the term `.065√(e q)` of (E.D4), which arises outside the core (`c₁ ≤ 1.955`, `c₁²/23.2 + .065²/.8 ≤ .171`). With `DF` above, (E.D6) still holds (`.0023, .0022`). (E.D5) is replaced by `C_Z(q+U)`.
To do: (1) `Admissible`; (2) (E.D2)–(E.D4); (3) mean and even degrees; (4) (E.JW) from `β·26.25·oddReserve/t`; (5) collection.
**Request to the II.B.2 plan:** (E.JW) needs (E.B1) BEFORE (E.TC) is applied. Export, for a harmonic link, with `D = sixHarmonics u x`:
```
stressSum D + (11.7*(6*D.q 3/13 - D.M 3) - 0.44*(9*√s*(∫ ξ, lengthDefect u ξ*⟪normalizedHarmonic u ξ, harmonicPart u 3 ξ⟫)/t) + 0.308*(1 - spreadGain x)*D.m) ≤ 0
```
(this is what the proof of (E.B1) gives; values `-.0525`, `-.0515` on maps 1 and 3). `third_harmonic_inequality` follows from it and (E.TC). `oddReserve` is `‖(aA+Z)ξ ∧ z_o‖²/s`, the quantity projected on `ξ_iξ_j` in II.D.4.

## 8. Risks

1. **`linarith` size in C1–C3.** Give the products explicitly (table §3); set every integral and every `K.G, K.H, …` to a variable before the final step; never unfold `T.α, T.L` there (only S1–S3 need them). If C3 is slow, first prove `t * K.sum … = (explicit sum)` by `ring`/`field_simp` as its own lemma.
2. Factor `s` between `wedgeMass`, `evenWedgeMass`, `currentDefect`, `wedgeDefect` (built from `v = Aξ`) and `oddReserve`, `evenContractionMass`, `loweredWedgeMass`, `raisedMass` (built from `V`).
3. The paper reserves `26.25L₀‖z_o∧v‖²`; the definition of the reserve here is the exterior square of the full rotation field `rotMap`, with coefficient `5.25(r-1)β`; for `r = 6` it is the paper's `26.25β`.
4. `contractionCost u 0` has a negative coefficient on `raisedMass u 0`; compute it exactly (E4), an upper bound changes `A_f`.
5. `D.rOdd`, `D.U` and both `tsum`s are `0` if not summable: E6 must come before any splitting.
6. `T.Dp t ≠ 0` suffices for the core; positivity is used only in S3a and S3b. In II.5/II.D it follows from `t < 4/3`.
7. Numeral casts: general-`d` lemmas give `((6:ℕ):ℝ)`; `hShift 6 = 25/4` by `norm_num [hShift]` as in `ArrayTrace.lean`. `sixScalars`/`sixHarmonics` projections are `rfl`.
8. Overlap: `normalized_frame`, isometry invariance, `degreeMass` sums and parity are planned three times (II.B.1, .3, .45). Keep one copy, before II.3 starts.
9. `M2`, `F11`, `F9` use vector-valued Cauchy–Schwarz only through scalar `sq_integral_le_of_sq_le`; avoid `Lp` for them.
