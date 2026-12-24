# Plan II.5 — `spreadBounds_of_reducedBounds` (the eight-column test with the diagonal correction)

Paper: main.tex 1919–2288. Nothing below was compiled. Every identity was checked with exact fractions and every inequality at its worst point (§6; scripts in `p2/py/II.5/`).

## 0. Target and verdict

`HarmonicMap/SixSphere/StressTest.lean`:
```lean
theorem spreadBounds_of_reducedBounds {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) : (sixScalars u x).SpreadBounds
```
**True exactly as stated**, given the chapter lemmas (`exterior_product_estimates`, `angular_energy_estimates`, `angular_inverse_estimates`, `degree_coupling`, `third_harmonic_inequality`,
`inverseMomentConstant_table`, `lengthVariance_le`) and the core inequality of `plans/II.3.md` §4. No hypothesis is missing. All constants of the paper's lines 1987–2288 that were tested are correct.
Smallest final margin: `.013` in row 1 (inherent: the best `β` gives `.0147`), so do not round the main constants further than below.

**Differences from the paper (each one shortens the Lean proof):**
1. II.5.1: no projections `Π_{≥3}`, no `r_y`, no positive part. One extra term `10 ∫ (odd part of χy)²` in the gap lemma makes the omitted column a POINTWISE quadratic form in `(p, q)` = (even, odd) part of the height `y = u·b`. The same `λ = 1.1` as in II.2, so the code of
   `first_column_ge` can be copied. Only `χ₀ ≥ .99` is needed.
2. II.5.2–3: the reciprocal is NOT kept exactly. Take the tangent at `u₀ = 0`: `ρ₀ = 1 + δ_z z`, `ρ₁ = z/18`. The paper expands to first order anyway; `H` becomes a polynomial, and it is smaller, which gives room in the even degrees and the mean.
3. `κ = 36β`, `σ = 5`, `V_c = 1.12 d` for both rows. Then the projection cost `𝒟` is exactly `0` in both rows, and the two rows differ only in `β`.
4. (E.AX) is only needed with `n_2` replaced by `1 - s - B` (elementary, X1 below), and the bound of the diagonal terms uses the existing residual lemmas of `Link/DegreeMass.lean`.

## 1. Notation

`𝔼 6 = EuclideanSpace ℝ (Fin 7)`, `∫` over its sphere with `sphereMeasure`; `A = firstHarmonic u`, `V = normalizedHarmonic u`, `ū = sphereAverage u`, `B = ‖ū‖²`, `s = firstHarmonicMass u`, `E = linkEnergy u`, `t = E - 6`, `D = sixHarmonics u x`
(`D.toSixScalars = sixScalars u x`, `D.x = x`, `D.s = s`, … all `rfl`), `d = spread x`, `X = x 0`, `x_7 = x 6`.

| paper | Lean |
|---|---|
| `δ` | `δ = min (x 6) 0.16`; `η = 0.08 * δ` |
| `p_i` | `(stressTest x).p i = 0.08 * min (x 6) 0.16 * (1 / x i - 1)` |
| `Z_i = α_i p_i`, `V_Z = Zξ/√s` | `corrMap u e T = V.comp (sourceDiag e T.p)` (II.3), `V_Z e_i = p_i V e_i` |
| `p_col = aV + V_Z` | `N = V.comp (sourceDiag e fun i => T.a + T.p i)` (= `rotMap u e T` of II.3) |
| `T_p` | `T.correction x = ∑ x_i p_i²` |
| `ρ, h_Z, c_Z` | `T.ρ = 2607/1400`, `2.25 kZ² = 7.960459…`, `4.5 kZ - 6 = 69/28 = 2.4642857…` |
| `m, z, w, e_*, q, U` | `D.m = d / D.z`, `D.z`, `D.w`, `D.eStar`, `D.q 2`, `D.U` |
| `M²` | `B / s = D.z * D.eStar` |

Junk values. If `x i = 0` for some `i`, then `x 6 = 0`, so `δ = 0` and ALL `p_i = 0 * (…) = 0`. Hence `x_i p_i = .08 δ (1 - x_i)` always holds. If `d = 0`: `m = 0`, `pairAverage = 0`; nothing special is needed. `q_2 = 0`: `θ = 0`; every use of `θ ≥ θ₀` is multiplied by `q_2` (case split in E9).
In rows written `a | b` the first number is for `β = .28`, the second for `β = .39`.
**`θ` and `θ₄` may be larger than 1** (they are averages of the `x_i`); no upper bound is used.

## 2. The mathematical argument

### 2.1 The trace (II.5.1)
Let `b` be a unit target vector `⟂ range A, ū` (there are `k - 7` of them, `exists_basis_perp`), `y = u·b`, `p = evenPart u · b`, `q = oddPart u · b`, `y = p + q`; `a = Vᵗū`, `f = ⟨ξ,a⟩ = V·ū`, `w₀ = 1.55 ū/√s`, `χ = χ₀ + f`, `M² = m' = B/s < .0036`.
(1) Degrees of `g = χ y`: degree 0 vanishes, degree 1 has mass `≤ (4/21)|a|²∫y²`. The odd part of `g` is `g_o = χ₀ q + f p`. By Parseval and parity `∫|∇g|² ≥ 14∫g² + 10∫g_o² - (24/7)|a|²∫y²`.
(2) `column_excess_ge` with `λ = 1.1`, `b' = 1.9`, `r' = 9/1.1 - 1 = 79/11`, and `∫|∇g|² = ∫y²(χ²|∇u|² + |a|² - f²)` give: column excess `≥ ∫ Φ` with
`Φ = 1.9(14χ²y² + 10 g_o² - (24/7)|a|²y²) + y²[-.9(|a|²-f²) - 12χf - 2⟨u,N(a-fξ)⟩ - (6.25+36/(6.25+r'))χ² - r'S + 12.5⟨Nξ,w₀⟩ + 6.25|w₀|²] + (square)`.
(3) Exactly `Φ - square = y²(C + M₁) + 19 g_o²`, `C = Kχ₀² + (K-12)f² - .9(|a|²-f²) - 1.9(24/7)|a|² - 2⟨u,N(a-fξ)⟩ - r'S + 6.25|w₀|²`, `M₁ = (2K-12)χ₀f + 12.5⟨Nξ,w₀⟩` (odd in `ξ`), `K = 26.6 - 6.25 - 36/(6.25+r') = 17.66980`.
`C ≥ 1.3`: `17.669·.99² = 17.317`, `r'S ≤ (79/11)·2.19664 = 15.776`, `2|⟨u,N(…)⟩| ≤ .132`, and `(.9 + 45.6/7)·1.95 m' = 14.458 m' ≤ 15.0156 m' = 6.25·1.55² m'`.
(4) `O = 2·1.3·p q + (p²+q²)M₁` is odd, so `∫O = 0`, and pointwise `Φ - O ≥ 1.3(p²+q²) + 2pqM₁ + 19(χ₀q + fp)² = 1.3p² + 2pq𝔅 + (1.3+19χ₀²)q² + 19f²p²`, `𝔅 = M₁ + 19χ₀f`. `|𝔅| ≤ 4.47χ₀`, so `𝔅² ≤ 19.99χ₀² ≤ 1.3·19χ₀² = 24.7χ₀²`. Hence `≥ 0`.

### 2.2 The comparison
Apply `core_comparison` to `K = ⟨stressTest x, stressParams β D, D⟩` (§3, C0). `testTrace ≥ 0`, `oddReserve ≥ 0`, `stressSum D ≤ -.11 δ m` (H-gain), and the diagonal terms give `≥ βδ(.71+.65m) - β(.048 q_2 + .1148 e)`. In `K.sum`: the `r_o` term is `≥ 0`, `𝒟 = 0`,
the coefficient of `e_*` pays `.1148β + Ke` (`Ke = 0` for `β = .28`, `4` for `β = .39`), and the even series with all its charges is `≥ 0`. What remains is, for `(β, Ke) = (.28, 0)` with `d < .20`, and `(.39, 4)` with `d < .1176`:
```
(STAR)  β*(1.7131 + 1.493*z - 0.04752/z) - 0.66 + (0.852 + 0.308*A - 0.02*z - β*(2.539176 + 0.958632*z/18)) * m + β*δ*(0.71 + 0.65*m) + 0.11*δ*m + Ke*e ≤ 0,     A = spreadGain x.
```
### 2.3 Conclusion
Row 1 (`β = .28`) contradicts `d ≥ .1176` (K3). So `d < .1176`, `(x_i - 1)² ≤ 6d < .84²`, `.16 < x_i < 1.84`, `δ = .16`. Row 2 (`β = .39`) gives `.58227z² + .0476z + 4 z e ≤ .02146` (K4), so `z < .156`, `Z₀ = z + 6ze < .16`, `w ≤ z/8 + 1.75ze < .0236`.

## 3. Files and lemmas

Import order: `StressFrame` ← `OddGap`, `StressColumn` | `StressScalar` (reals only) | `Defs/StressCore` ← `StressDiagonal`, `StressEven`, `StressCore` ← `StressTest`. Header, notations and opens as in `SixSphere/FirstColumn.lean`. In the tables: (n) = estimated lines.
**Parallel groups:** F, A1, A3, A4, X1, K3, K4 at once; A2 after R1; X2, X3, G after F and X1; E, N after C0; A5, A6 after F and A2; K1, K2, K5 last. Part A needs nothing from II.3/II.4.

### 3.0 What I need from the other plans

| need | exact statement | source; if missing |
|---|---|---|
| R1 | `harmonicComponentSq_evenPart`, `harmonicComponentSq_oddPart`, smoothness of `ξ ↦ g (-ξ)` | II.B.45 **S4** (needs S3) |
| R2 | `0 < lengthMean x` (inside D7b) and `lengthMean x ≤ 1` | II.B.45 D7b, II.3 M0; else 20 lines: `1 = ∫φ² ≤ √1.95·∫φ` |
| R3 | `Defs/ComparisonCore.lean`, `core_comparison` | II.3 §4 |
| R4 | E5: `1 - 18*(D.w/D.z) = D.rOdd - 24*D.eStar - 10*D.q 2 + ∑' i, (sphericalEigenvalue 6 (2*i+4) - 24) * D.q (2*i+4)`; `0 ≤ D.rOdd`; `0 ≤ D.q j` | II.3 E5 |
| R5 | `Summable fun i => sphericalEigenvalue 6 (2*i+2) * D.q (2*i+2)`; `Summable fun i => D.q (2*i+2)`; `Summable fun i => K.tail cost (2*i+4)`; `Summable fun i => K.A (2*i+2) * D.N (2*i+2)` with `cost j = contractionCost u j / t` | II.3 E6, or the II.4 file `CoreUses.lean`. Fallback for the last two (40): `Summable.of_norm_bounded` by `C·λ_j q_j` with `abs M_j ≤ 3q_j`, `abs N_j ≤ (X/4)(q_j+q_{j+2})`, `0 ≤ cost j ≤ (17/8)X q_j`, `100/ν_j ≤ 100` |
| R6 | the lower bound X1 for `7∫ gradNormSq (homExt u) ξ * ⟪ξ,b⟫^2` | II.4 `CoreUses.lean` ((E.AX)); a version with `(√B+√(4n₂/3))²` is as good (`n₂ ≤ 1-s-B`). Fallback: X1 below, self-contained |
| R7 | `even_absorb` (E2) and `tail_ge` (E3) | shared with II.4; full statements and proofs below, use whichever exists |
| R8 | F2 of II.3: `⟪V (sourceDiag e m ξ), V (sourceDiag e n ξ)⟫ = ∑ i, m i * n i * (x i * ⟪ξ, e i⟫^2)`; `∑ i, x i * T.p i = 0`-type facts | II.3 F2; else F6 below (30) |

### Group F — `SixSphere/StressFrame.lean` (imports `EightColumns`, `Exclusion`, `MatchedTest`). F1–F5 are about seven numbers

Hypotheses `hx : ∀ i, 0 ≤ x i`, `ha : Antitone x`, `hsum : ∑ i, x i = 7`, `hX : x 0 < 1.95`, `hδ : δ = min (x 6) 0.16`.

**F1** (30) `stress_axis : 0 ≤ δ ∧ δ ≤ 0.16 ∧ (∀ i, δ ≤ x i) ∧ (∀ i, x i ≤ 1.95) ∧ ∀ i, (stressTest x).p i = 0.08*δ*(1/x i - 1) ∧ x i * (stressTest x).p i = 0.08*δ*(1 - x i)`.
`ha (Fin.le_last i)` (`Fin.last 6 = 6` by `rfl`), `ha (Fin.zero_le i)`; last claim: `by_cases h : x i = 0`; if yes `δ = 0` by `le_antisymm`, `simp`; if no `field_simp`.

**F2** (45) one number: `0 ≤ δ → δ ≤ 0.16 → δ ≤ y → y ≤ 1.95 → p = 0.08*δ*(1/y-1) → -0.0064 ≤ p ∧ p ≤ 0.08 ∧ y*p^2 ≤ 0.0064*δ*(y-1)^2 ∧ y*p^2 ≤ 0.0064*δ ∧ (0.56+p)^2*y ≤ 0.6116`.
`y = 0`: `δ = 0`, `p = 0`. `y > 0`: put `c = δ/y ∈ [0,1]`; `p = .08(c - δ)`. Then `p ≤ .08`; `p ≥ -.0064`: `c ≥ δ/1.95`, `c - δ ≥ -.4872·.16`. `y p² = .0064 c δ (1-y)²` (`field_simp`), `c ≤ 1`, `(1-y)² ≤ 1`.
Last: `y ≥ 1 ⟹ c ≤ δ ⟹ -.0064 ≤ p ≤ 0`, `(.56+p)² ≤ .3136`, `.3136·1.95 = .61152`; `y ≤ 1 ⟹ (.56+p)² ≤ .4096`.

**F3** (40) `∑ x_i p_i = 0`; `∑ x_i p_i² ≤ 0.0448*δ*spread x`; `∑ (x_i p_i)² = 7*(0.08*δ)^2*spread x`; `∑ (0.56+p_i)^2 * x_i ≤ 2.19664` if moreover `spread x ≤ 0.20`.
F1, F2, `Finset.sum_le_sum`, `spread` unfolded (`∑ (x i-1)^2 = 7 * spread x`). Last: `= .3136·7 + 1.12·0 + ∑x_ip_i² ≤ 2.1952 + .0448·.16·.20 = 2.1966336`.

**F4** (20) `(spread x < 0.1176 → δ = 0.16) ∧ (0.1176 ≤ spread x → (1-δ)^2/6 ≤ spread x)`. `sq_sub_one_le_spread hsum 6` (`SixSphere/Exclusion.lean`): `(x 6-1)² ≤ 6d`. If `d < .1176` and `x 6 ≤ .16` then `.7056 ≤ (x 6-1)² ≤ 6d < .7056`. Second: `rcases min_cases`; `.84²/6 = .1176`.

**F5** (55) `spread x ≠ 0 → 0.195*δ ≤ pairAverage x (fun a b => a*b/((a+2*b)*(b+2*a)))`.
Scalar step: for `a, b ∈ [δ,1.95]`, `0 ≤ δ ≤ .16`: `.195δ ≤ a b/((a+2b)(b+2a))`. If `δ = 0`: `0 ≤ …` by `positivity`-type (`div_nonneg`). Else `le_div_iff₀`; `(a+2b)(b+2a) = 9ab + 2(a-b)²`; wlog `b ≤ a` (`rcases le_total`, the claim is symmetric):
need `.39δ(a-b)² ≤ ab(1-1.755δ)`. `ab ≥ aδ`; `(a-b)² ≤ (a-δ)² ≤ a(a-δ) ≤ a(1.95-δ)`; so it suffices `.39(1.95-δ) ≤ 1 - 1.755δ`, i.e. `1.365δ ≤ .2395` (true: `.2184`). Give these three products to `nlinarith`/`linarith` as `mul_le_mul_of_nonneg_left`.
Sum: `sum_pair_sq hsum` (`Exclusion.lean`) `: ∑ i, ∑ j ∈ Ioi i, (x i - x j)^2 = 49 * spread x`; divide: weights sum to 1, `Finset.sum_le_sum` twice, `Finset.sum_div`, `Finset.sum_mul`.

**F6** (30; skip if II.3 F2 exists) `hF`, `hs : 0 < s`: `‖V (sourceDiag e m v)‖^2 = ∑ i, m i^2 * (x i * ⟪e i, v⟫^2)` and `⟪V v, V (sourceDiag e m v)⟫ = ∑ i, m i * (x i * ⟪e i, v⟫^2)`.
As the first ten lines of `normSq_normalizedHarmonic_le` (`EightColumns.lean`) with `sourceDiag e m v = ∑ i, (m i * ⟪e i, v⟫) • e i`.

**F7** (45) for `N := V.comp (sourceDiag e fun i => 0.56 + p i)` and `Zm := V.comp (sourceDiag e p)`, `p = (stressTest x).p`: `‖N v‖^2 ≤ 0.6116*‖v‖^2`; `∑ i, ‖N (EuclideanSpace.single i 1)‖^2 ≤ 2.19664`; `‖Zm v‖^2 ≤ 0.001024*‖v‖^2`; `-(0.0128*0.95)*‖v‖^2 ≤ ⟪V v, Zm v⟫`.
F6, F2, `e.sum_sq_inner_right`; second: `sum_inner_apply_orthonormalBasis (EuclideanSpace.basisFun (Fin 7) ℝ) e N N` (`LinearAlgebra/OrthonormalTrace.lean`), `N (e i) = (.56+p i) • V (e i)` (`sourceDiag_apply_basis`), `‖V (e i)‖² = x i`; F3. Last: `p_i x_i = .08δ(1-x_i) ≥ -.0128·.95`.

### Group A — the trace. `SixSphere/OddGap.lean` (A1, A2), `SixSphere/StressColumn.lean` (A3–A6)

**A1** (15 net) Refactor `linear_mul_height_gap` (`SixSphere/LinearHeight.lean`, line 217): its proof establishes `h0`, `h1`; export them as
`linear_mul_height_low : harmonicComponentSq 6 0 g = 0 ∧ harmonicComponentSq 6 1 g ≤ 4/21*‖a‖^2*∫⟪u ξ,b⟫^2` with `g = fun ξ => (χ₀+⟪ξ,a⟫)*⟪u ξ,b⟫`, hypotheses unchanged, and let the old theorem use it.

**A2** (75)
```lean
theorem linear_mul_height_gap_odd (hu : IsSmoothLink 6 k u) (a : 𝔼 6) (χ₀ : ℝ) {b : 𝔼 k} (hb0 : ⟪sphereAverage u, b⟫ = 0) (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    (hg : ContDiffOn ℝ ∞ (homExt fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6))) :
    14 * (∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
      + 10 * (∫ ξ, (χ₀ * ⟪oddPart u ξ, b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u ξ, b⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
      - 24 / 7 * ‖a‖ ^ 2 * (∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    ≤ ∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ ∂(sphereMeasure (𝔼 6))
```
`g_e ξ = 1/2*(g ξ + g (-ξ))`, `g_o ξ = 1/2*(g ξ - g (-ξ))`, `I_e, I_o` their squared norms, `N_j = harmonicComponentSq 6 j g`. `integral_gradNormSq_ge_degrees hg` (`OmittedColumns.lean`): `36I - 36N_0 - 30N_1 - 22N_2 - 12N_3 ≤ E_g`.
R1 and `sum_harmonicComponentSq_le _ 4` (same file) for `g_e`, `g_o`: `N_0 + N_2 ≤ I_e`, `N_1 + N_3 ≤ I_o`. `I = I_e + I_o` (`2 g_e g_o` is odd). A1: `N_0 = 0`, `N_1 ≤ (4/21)‖a‖²Y`. Identity: `36I - 36N_0 - 30N_1 - 22N_2 - 12N_3 - (14I + 10I_o - 14N_0 - 18N_1) = 22(I_e-N_0-N_2) + 12(I_o-N_1-N_3)`.
`g_o ξ = χ₀*⟪oddPart u ξ,b⟫ + ⟪ξ,a⟫*⟪evenPart u ξ,b⟫` for every `ξ`: `simp [evenPart, oddPart, inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left]; ring`.

**A3** (30) `stress_chi_ge {s B t ρ} (hs : 0.9557 ≤ s) (hs1 : s + B ≤ 1) (hB : 0 ≤ B) (ht : 0 < t) (ht1 : t < 0.33) (hgap : 8*(1-B-s) ≤ t+6*B) (hρ : 0 < ρ) (hρs : ρ^2 = s) : 0.99 ≤ (13.64*s + 67.8125*B)/((13.75-5*t)*ρ)`.
`ρ ≤ (1+s)/2`; `le_div_iff₀`; `mul_le_mul_of_nonneg_left`. With `a = 1-s ≤ min(.0443, t/8+1.75B)`: `RHS - .99(13.75-5t)(1+s)/2 = .0275 - 6.83375a + 4.95t - 2.475ta + 67.8125B`; use `t*(.0443-a) ≥ 0`, then `linarith` (value `≥ .0275 + 3.98t + 55B`). Model: `first_chi_ge`.

**A4a** (30) `stress_multiplier_ge {K χ f G A2 g S m} (hK : 17.669 ≤ K) (hχ : 0.99 ≤ χ) (hG : 0 ≤ G) (hA : f^2+G = A2) (hA2 : A2 ≤ 1.95*m) (hm1 : m ≤ 0.0036) (hg : g^2 ≤ 0.6116*G) (hS : S ≤ 2.19664) : 1.3 ≤ K*χ^2 + (K-12)*f^2 - 0.9*G - 1.9*(24/7)*A2 - 2*g - (9/1.1-1)*S + 6.25*(1.55^2*m)`.
`g ≤ .066` (`abs_le_of_sq_le_sq'`, `.6116·.00702 = .0042934 ≤ .066²`); `17.669*.99^2 ≤ K*χ^2` (`mul_le_mul`); `0 ≤ (K-12)f²`; `G ≤ A2`; `linarith` (margin `.109`).

**A4b** (30) `stress_quadratic_nonneg {K χ f n p q} (hK, hK1 : K ≤ 17.67) (hχ) (hf : f^2 ≤ 0.00702) (hn : n^2 ≤ 0.0053) : 0 ≤ 1.3*(p^2+q^2) + 2*p*q*((2*K-12)*χ*f + 12.5*n) + 19*(χ*q+f*p)^2`.
`B := (2K+7)*χ*f + 12.5*n`. `|f| ≤ .0838`, `|n| ≤ .0729`, `|B| ≤ 42.34·.0838χ + .9113 ≤ 4.47χ` (`abs_add_le`, `abs_mul`), `B² ≤ 24.7χ²`. Then `1.3*goal = (1.3p+Bq)² + (24.7χ²-B²)q² + 1.69q² + 24.7f²p²` (`ring`), each summand `≥ 0`.

**A5a** (60) pointwise. For `ξ` on the sphere, `y = ⟪u ξ,b⟫`, `p = ⟪evenPart u ξ,b⟫`, `q = ⟪oddPart u ξ,b⟫`, `f = ⟪ξ,a⟫`, and `R ξ` = the same function as `R` in `first_column_ge` (`FirstColumn.lean`) with `1.75` replaced by `S := ∑ i, ‖N (EuclideanSpace.single i 1)‖^2` and WITHOUT the last square:
`2*1.3*(p*q) + (p^2+q^2)*((2*K-12)*χ₀*f + 12.5*⟪N ξ,w₀⟫) ≤ 1.9*(14*((χ₀+f)*y)^2 + 10*(χ₀*q+f*p)^2 - 24/7*‖a‖^2*y^2) + R ξ`, `K := 14*1.9-(6.25+36/(6.25+(9/1.1-1)))`.
Hypotheses as in A5b. `y = p+q`. Difference `= y²*(C-1.3) + [A4b expression]` by `ring` after `generalize` of the inner products (checked exactly, `column.py`). `C ≥ 1.3` from A4a with `g = ⟪u ξ, N(a - f•ξ)⟫`, `G = ‖a‖²-f²` (the block `e1, hG, hg1` of `first_column_ge`, `.25X` replaced by `.6116`);
`n = ⟪N ξ,w₀⟫`: `n² ≤ .6116·2.4025·m ≤ .0053`.

**A5b** (100; model: `first_column_ge`, copy it)
```lean
theorem stress_column_ge (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k) (a : 𝔼 6) {χ₀ m : ℝ} {b : 𝔼 k} (hb : ‖b‖ = 1)
    (hNb : ∀ v, ⟪N v, b⟫ = 0) (hwb : ⟪w₀, b⟫ = 0) (hb0 : ⟪sphereAverage u, b⟫ = 0) (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    (hS : ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2 ≤ 2.19664) (hN : ∀ v, ‖N v‖ ^ 2 ≤ 0.6116 * ‖v‖ ^ 2) (hw : ‖w₀‖ ^ 2 = 1.55 ^ 2 * m) (ha : ‖a‖ ^ 2 ≤ 1.95 * m) (hm : 0 ≤ m) (hm1 : m ≤ 0.0036) (hχ : 0.99 ≤ χ₀) :
    scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
      ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ)
```
`column_excess_ge … (S := ∑ …) … rfl`; `integral_gradNormSq_linear_mul_height`; A2. New compared with the model: `O ζ := 2*1.3*(p ζ*q ζ) + (p ζ^2+q ζ^2)*((2*K-12)*χ₀*⟪ζ,a⟫ + 12.5*⟪N ζ,w₀⟫)` satisfies `O (-ζ) = -O ζ` for all `ζ`, so `∫ O = 0` by `sphere_integral_eq_zero_of_odd` (`Sphere/Moments.lean`).
Integrate A5a (`integral_mono`, or `integral_nonneg` of the difference, then split as in the model). `evenPart u`, `oddPart u` are continuous on the sphere (`cu` and `cu.comp` with `ξ ↦ -ξ`; on the subtype use `(continuousOn …).comp_continuous`).

**A6** (100; model `firstTest_trace_nonneg`, `EightColumns.lean`) `stressTest_trace_nonneg (hk) (hu) (hF) (h1 : InitialBounds) (h13 : ReducedBounds) : 0 ≤ testTrace u e x (stressTest x)`.
Same skeleton: `exists_basis_perp (m := k-7)`, `finrank_harmonic_range_le`, `testField_eq_columnField`, `contDiffOn_columnField`, `reducedTrace_nonneg_of_omitted` with `r = 7`. `(testMatrix u e T).adjoint (b α) = 0`: `⟪V (…), b α⟫ = 0` directly (`hb2`), no need for a constant multiplier.
Then A5b with `N = V.comp (sourceDiag e fun i => T.a + T.p i)`, `w₀ = (1.55/√s) • ū`, `a = 1 • V.adjoint ū`, `m = B/s`. `hS`, `hN`: F7. `ha`: `normSq_normalizedHarmonic_adjoint_le` with `s*x 0*(B/s) ≤ 1.95*(B/s)`: `‖Vᵗū‖² ≤ x 0*B = (x 0*s)*(B/s)`, `s ≤ 1`. `hm1`: `h13.mean_lt`.
`hχ`: A3 with `ρ = √s`; `t = s*z < .32` from `h13.z_lt`; `s ≥ .9557` from `h13.w_lt` (`(1-s)/s < .0463`); `hgap` from `energy_splitting` (`InitialBounds.lean`), and `TestCoeffs.χ₀` unfolds to the quotient as in the last lines of the model (`C₁ = 13.64`, `Pc*c = 67.8125`).

### Group X — `SixSphere/AxisEnergy.lean` ((E.AX); skip X1 if II.4 delivers it)

**X1** (90) for `hu : IsSmoothLink 6 k u`, `hharm`, `‖b‖ = 1` (`b : 𝔼 6`), `R := 1 - s - B`:
`8 - 2*‖firstHarmonic u b‖^2 - 8*(5*B + 5/4*(4/3*R)) ≤ 7*∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ:𝔼 6), b⟫^2`.
For a coordinate `α` of the target let `u_α = ⟪u, c_α⟫`, `c = EuclideanSpace.basisFun`, `g_α ξ = (0+⟪ξ,b⟫)*u_α ξ`. `integral_gradNormSq_linear_mul_height hu hharm b 0 (c α)`: energy `= ∫u_α²(f²|∇u|² + 1 - f²)`; sum over `α` (`∑u_α² = 1`, `∫f² = 1/7`): `∫f²|∇u|² + 6/7`.
`integral_gradNormSq_ge_degrees` and `sum_harmonicComponentSq_le _ 4`: energy `≥ 14∫g_α² - 14N_0 - 8N_1`. `N_0 = (∫g_α)² = (‖·‖: ⟪A b,c_α⟫/7)²` (`harmonicComponentSq_zero`, `sphere_integral_inner_mul_inner`), sum `‖A b‖²/49`.
`N_1 = 7‖∫g_α ξ‖²` (`harmonicComponentSq_one`); `∫ f u_α ξ = (⟪ū,c_α⟫/7) • b + ∫ f w_α ξ`, `w = linkResidual u` (the part `Aξ` is odd: `sphere_integral_eq_zero_of_odd` on inner products with a fixed vector; `sphere_inner_moment`);
`‖x+y‖² ≤ 5‖x‖² + (5/4)‖y‖²`; `normSq_integral_linear_mul_le` (`LinearHeight.lean`): `‖∫ f w_α ξ‖² ≤ (4/147)∫w_α²`; `∑_α∫w_α² = R` (`sphere_pythagoras`, as in `energy_splitting`). Multiply by 7: `49·4/147 = 4/3`.

**X2** (30) under (E.1),(E.13): `IsLinearBound u 7 70`. For `b ≠ 0` scale to `‖b‖ = 1`; `∫⟪ξ,b⟫² = ‖b‖²/7` (`sphere_inner_moment`). Need `85.75 - 5*(8 - 2‖A b‖² - .7347) ≤ 70`, with `‖A b‖² = s‖V b‖² ≤ s*x 0 ≤ 1.95` (`normSq_normalizedHarmonic_le`): value `68.93`. `5·.0036 + (5/3)·.0443 = .09183`, `·8 = .7347` (`B ≤ .0036`, `R ≤ .0443`).

**X3** (25) `∫ ‖conformalField u (e i) ξ‖^2 ≤ 0.57 + 5/7*(s * x i)`. `conformalField_stress hu hharm (e i)` (`Link/Stress.lean`, `d = 6`): `2G_i + 5∫|∇u|²⟪ξ,e i⟫² = E`, `E ≤ 6.32`; X1 with `b = e i`, `‖A e_i‖² = s x_i` (`hF.inner_firstHarmonic`): `G_i ≤ 3.16 - (5/14)(7.2653 - 2s x_i) = .5653 + (5/7)s x_i`.

### Group G — `SixSphere/StressDiagonal.lean` (after F, X, `Defs/ComparisonCore`)

**G1** (30) `w : 𝔼 k`: `∫ ⟪u ξ, w⟫^2 ≤ ‖(firstHarmonic u).adjoint w‖^2/7 + ‖w‖^2*(B + (t+6*B)/8)`. `integral_component_eq` .1 (`Link/DegreeMass.lean`), `⟪ū,w⟫² ≤ ‖w‖²B`, `residual_le_total` .2 with `0 ≤ residualExcess` (`residualExcess_nonneg`).

**G2** (60) `T = stressTest x`: `∫ ξ, currentPairing (d := 6) u (fun ζ => corrMap u e T ζ) (corrMap u e T) ξ ≤ -(s/7)*∑ i, (x i*T.p i)^2 + 7/8*(t+6*B)*∑ i, x i*T.p i^2`.
`(integral_currentPairing_clm_bounds hu.contDiffOn (corrMap u e T) e).2` (`Link/ArrayCurrent.lean`). `⟪A e_i, corrMap e_j⟫ = √s p_i x_i δ_ij`, so the first bracket is `s(∑x_ip_i)² - s∑(x_ip_i)² = -s∑(x_ip_i)²` (blocks `g1`, `g3` in `SixSphere/SecondMatchedTest.lean`, lines 57–90).
Series: `((j:ℝ)+6+1)*c = (j+2)*c + 5*c`; for `b = corrMap (e i)`: `tsum_degree_mul_le` gives `∑(j+2)c ≤ 2R(b)+.1X(b)`, `(hasSum_degree_tail _).1` with `integral_component_eq` gives `∑c = R(b)`; `7R + .1X ≤ (7/8)(8R+X) ≤ (7/8)‖b‖²(t+6B)` (`residual_le_total`), `‖corrMap (e i)‖² = x_i p_i²`. Exchange `tsum` and `∑ i` as in block `g6` there.

**G3** (55) `diagSquare u e x (stressTest x) ≤ 12*T.correction x + 6.2*∑ i, (x i*T.p i)^2` under (E.1),(E.13).
`diagSquare` unfolded: coefficients `6.25`, `6`, `2.25kZ² = 7.960459`, `4.5kZ-6 = 69/28`. Per `i`, with `P = x_ip_i² ≥ 0`, `Q = (x_ip_i)²`: G1 for `w = V e_i` (`‖Vᵗ… ‖`: `A.adjoint (V e_i) = √s x_i e_i`): `p_i²∫⟪u,Ve_i⟫² ≤ sQ/7 + .0463P`; X3: `P G_i ≤ .57P + (5/7)sQ`.
Sum: `P`: `6.25 + .2778 + 4.5375 + .7366 = 11.802 ≤ 12` (`t+6B ≤ .3416`); `Q`: `s(6/7 + 5.68604 - .35204) = 6.1912s ≤ 6.2`.

**G4** (30) scalar. `{δ z w e q m s t d dS Tp Q r x6 wz}` with `η = 0.08*δ`, `0 ≤ δ ≤ .16`, `.9557 ≤ s`, `t = s*z`, `z > 0`, `d = z*m`, `0 ≤ m, w, e, q, x6, wz`, `wz ≤ 1/18 + 5/9*q + 4/3*e`, `dS ≤ 12*Tp + 6.2*Q`, `Tp ≤ .56*η*d`, `Q = 7*η^2*d`:
`δ*(0.71+0.65*m) - (0.048*q+0.1148*e) ≤ η*(2607/280*(1+(1+w)*m) + 6.72*(m-(1-x6)*wz)) - dS/t`.
`dS/t ≤ 7.2756 η m/s ≤ 7.6132 η m` (`div_le_iff₀`, `1 ≤ 1.0464 s`). Products: `η*(wz bound)`, `η*x6*wz ≥ 0`, `η*w*m ≥ 0`, `(.0128-η)*q ≥ 0`, `(.0128-η)*e ≥ 0`, `(.0128-η)*(η*m) ≥ 0`. Values: `.08·8.9373 = .71499`, `.08·8.4175 = .6734`, `.0128·6.72·5/9 = .04779`, `.0128·6.72·4/3 = .11469`.

**G5** (35) Lean form of the gain in `core_comparison`: `0 ≤ oddReserve u e T` (Cauchy–Schwarz, `integral_nonneg`), G3, F3, G4 times `β`:
`β*(δ*(0.71+0.65*D.m)) - β*(0.048*D.q 2+0.1148*D.eStar) ≤ β*(5.25*(T.r-1)*oddReserve u e T - diagSquare u e x T)/t + β*η*(5*T.ρ*(1+(1+D.w)*D.m) + 2*T.a*(T.r-1)*(D.m-(1-x 6)*(D.w/D.z)))`. `wz = D.w/D.z` from R4 (`r_o ≥ 0`, `tsum_nonneg` with `λ_{2i+4} ≥ 36`).

**G6** (35) `stressSum D ≤ -(0.11*δ*D.m)` if `spread x ≤ 0.20`. `third_harmonic_inequality` is `stressSum D + .308*m*(3-2A)^2/3*pairAverage … ≤ 0` (unfold `stressSum`, `linarith`). `A = 21d/(9+23d) ≤ .3089` (`div_le_iff₀`), `(3-2A)² ≥ 5.67`, F5, `m ≥ 0`: `.308·5.67/3·.195 = .11351`. `d = 0`: `m = 0`.

### Group C — `Defs/StressCore.lean` and `SixSphere/StressScalar.lean`

**C0** (35, definitions; do not name the file `SixSphere…`)
```lean
noncomputable def stressParams (β : ℝ) (D : SixHarmonics) : CoreParams where
  β := β;  ρ₀ := 1 + 61 / 198 * D.z;  ρ₁ := D.z / 18;  σ := 5;  κ := 36 * β;  C := 0.082;  Dm' := 3 * β;  Df := 70;  η := 0.08 * min (D.x 6) 0.16
  cD := 1.25;  cE := 0.685;  DF := 16.3 * β;  CZ := 0.078 * β;  Vc := 1.12 * spread D.x
noncomputable def stressCore (β : ℝ) (D : SixHarmonics) : Core := ⟨stressTest D.x, stressParams β D, D⟩
```
**C1** (40) constants of `T = stressTest x`, each `norm_num [TestCoeffs.…, stressTest]`:
`Dc 13.75, Pc 43.75, Yc 37.5, C₁ 13.64, b₂ .4356, A' .37632, h₀ .130368, T₀ .958632, L 24.868, τ 4/11, δz 61/198, α 4.92032, Ds .04752, Tf 107.9225, K₁ 7.91, KZ 31.375, 5ρ 2607/280, Dp t = 13.75-5t`.

**C2** (50) for `K = stressCore β D`, `d = spread D.x`, `η = 0.08*min (D.x 6) 0.16`: `K.G = 0.36+β*(0.958632-2607/280*η)`; `K.H = β*((24.868+0.301056*D.z+1.806336*(D.w+D.z/18)+0.958632*d)/18+4.92032*(D.z/18))+0.36*d/18`; `K.L₀ = 0.37632*β`; `K.JStar = 2.346624*β`; `K.Lc = 65.1*β`;
`K.W = 19.7568*β+16*K.G+5.4`; `K.DH = 12.225024*β`; `K.Dm = 7.58976*β`; `K.Af = 39.58005*β`; `K.F₀ = 1927247/1125000+2310344/1546875*D.z-0.04752/D.z`; `K.F₁ = 2.539176+0.958632*D.z/18`. Unfold, C1, `ring`.

**C3** (50) `stress_scalar_bounds` from `h1, h13, energy_splitting`: `0 < z < .32`, `.9557 ≤ s ≤ 1`, `0 ≤ e`, `0 ≤ z*e ≤ .0036`, `z*e = B/s`, `0 ≤ w`, `w ≤ z/8+1.75*(z*e)`, `.9557*z ≤ t ≤ z`, `t+6*B ≤ .3416`, `t*e = B ≤ z*e`, `0 ≤ d < .20`, `Z₀ = z+6*(z*e)`, `d = z*D.m`, `0 ≤ D.m`. `field_simp`/`div_le_iff₀`.

All scalar lemmas below take `hβ : β = 0.28 ∨ β = 0.39`; start with `rcases hβ with rfl | rfl` so that everything is numeric, and use the bounds
`G ∈ [.595,.6285]`, `H ∈ [.3868,.422]` for `β = .28` (`d ≤ .20`); `G ∈ [.6873,.7339]`, `H ∈ [.5388,.583]` for `β = .39` (`d ≤ .1176`) (**C4**, 25 lines, from C2, C3 by `linarith`).

**N1** (45, mean) with `Ke = 0` for `β = .28`, `Ke = 4` for `β = .39`:
`0.1148*β + Ke ≤ K.meanCoeff - K.P.κ*D.t*D.R₀ - K.P.σ - K.P.β*K.P.cE`.
Unfold to `-24H - 1.8 - 6G + 23.0496β + β(3.1(596.75/Dp - 21) - 15.015625(1+7w) + 4598.53515625·(z e)/Dp) - 36β t(1+6e) - 5 - .685β`, `Dp = 13.75-5t`. First: `(1+4/11*t)/13.75 ≤ 1/Dp` (`(1+4t/11)(13.75-5t) = 13.75-(20/11)t²`), hence `596.75/Dp ≥ 43.4+15.7818t` and
`4598.535·(ze)/Dp ≥ 334.4(ze)`; `36βt(1+6e) = 36β(t+6B) ≤ 36β(t+6ze)`. Then `linarith` with C3 (`t ≥ .9557z` is the needed side, `w ≤ z/8+1.75ze`). Margin `1.13` in both cases.

**N2** (30) for `0 ≤ v ≤ 1`: `16.3β ≤ G/0.082 - (65.1β)²v/(32·36β) - 1.25β`; hence `K.projectionCost = 0` (`DH ≤ DF ≤ D₀`: both `max 0 (…) = 0`) and `Admissible.paid`. `(65.1β)²/(1152β) = 3.67883β`. Margins `1.31, .10`. `v = D.vStar`: `≥ 0` from `q ≥ 0`, `R₀ > 0`; `≤ 1` from `angular_energy_estimates` .2 (left side `≥ 0`).

**N3** (40) `0.85 ≤ K.rφ ∧ K.rφ ≤ 1`. With `μ = lengthMean x ∈ (0,1]` (R2) and `a = lengthWeight s x/√s`: `angular_inverse_estimates` .1 gives `1/μ ≤ a ≤ √(1+2d/9) ≤ 1+d/9`. Lower: `28Gμ + Lc/μ ≥ 28G + Lc` since `(1-μ)(Lc/μ-28G) ≥ 0` (`Lc = 65.1β ≥ 28G`: `18.228 ≥ 17.598`; `25.389 ≥ 20.55`);
`28G + Lc ≥ 1.7W ⟸ .8G + 31.51β ≥ 9.18` (value `9.299`). Upper: `28G + Lc(1+d/9) ≤ 2W`.

**N4** (40) field `variance` with `Vφ = 0.017*d`: `lengthVariance_le` .2 (N3, `d ≤ .20`). `(W√(.017d) + 116.25β√(T_p/(7s)))² ≤ 20·1.12d`: `√(.017d) ≤ .1304√d`, `T_p/(7s) ≤ .0448·.16d/(7·.9557) ≤ (.03274)²d` (F3), so the bracket is `≤ (.1304W + 3.80603β)√d ≤ 4.7247√d` (`W ≤ 24.848`), `4.7247² = 22.323 ≤ 22.4`.

**N5** (40) field `cross`: `35.28*(⟪V,y⟫⟪V_Z,y⟫ - ⟪V,V_Z⟫‖y‖²) ≤ 1.25⟪V,y⟫² + .685‖y‖²`. F7: `⟪V_Z,y⟫² ≤ .001024‖y‖²` (`real_inner_mul_inner_self_le`), `-⟪V,V_Z⟫ ≤ .01216`. `0 ≤ (√1.25…)`: use `35.28αω ≤ 1.25α² + 248.93568ω²` (`nlinarith [sq_nonneg (2.5*α - 35.28*ω)]`, exact: `(2.5α-35.28ω)²/5`). `.25492 + .42901 = .68392 ≤ .685`.

### Group E — `SixSphere/StressEven.lean`. `ch := K.P.Vc + K.P.β*K.P.cE + K.P.CZ + 21*K.G*lengthVariance x 1 ≤ 1.12d + .763β + .357Gd` (`lengthVariance_le` .2 with `r = 1`)

**E1** (20) `pair_absorb : |N| ≤ X/4*√(q*q') → 0 ≤ q → 0 ≤ q' → 0 ≤ X → 0 ≤ g → 0 ≤ h → (A*X/8)^2 ≤ g*h → -(g*q+h*q') ≤ A*N`; and `pair_absorb' : N^2 ≤ q*q'*L₂ → A^2/4*L₂ ≤ g*h → …` same conclusion. `(A N)² ≤ 4gh·qq' ≤ (gq+hq')²`, `abs_le_of_sq_le_sq'`.

**E2** (30)
```lean
theorem even_absorb {Q N A T g h : ℕ → ℝ} {C : ℝ} (hg : Summable fun i => g i * Q i) (hh : Summable fun i => h i * Q i) (hT : Summable T) (hN : Summable fun i => A i * N i)
    (h0 : g 0 * Q 0 ≤ C * Q 0) (hpair : ∀ i, -(g i * Q i + h (i+1) * Q (i+1)) ≤ A i * N i) (hdeg : ∀ i, (g (i+1) + h (i+1)) * Q (i+1) ≤ T i) :
    0 ≤ C * Q 0 + (∑' i, T i) + ∑' i, A i * N i
```
`Summable.tsum_le_tsum` twice, `hg.tsum_eq_zero_add`, `(summable_nat_add_iff 1).2`, `Summable.tsum_add`, `tsum_neg`; `linarith`.

**E3** (40) `tail_ge`, `j = 2i+4`, `n = (j:ℝ)`, `λ = sphericalEigenvalue 6 j`, `ν = nuDegree j`, `cost j = contractionCost u j/t`: `[H(λ-24)+.3(λ-6)+8G+J+L₀(36.25+100/ν) - 2n/(2n+7)*(.27λ+5.22+8G+J+L₀(36.25+12.5/ν)) - 85/8*x 0*L₀] * D.q j ≤ K.tail cost j`.
`degree_coupling` .2; `exterior_product_estimates` .8 divided by `t`; the bracket multiplying `M_j` is `≥ 0`. Identity `.4λ+2.1-.13(λ-24) = .27λ+5.22`.

**E4** (45, degree two) for `θ ≥ θ₀` (`θ₀ = .087 | .30`), `X ≤ 1.95`, `d ≤ .20 | .1176`: `r₂*(.098d+.036+(.146+.056(X-2))θ) ≤ K.Q₂ - 1.12d - .811β`, `r₂ = 10.45 | 11.95`.
`Q₂` with `β` numeric is linear in `H, G, X, d, θ, Gθ`. Products: `(G-G₋)*θ ≥ 0` (coefficient `32/11-1.2`), `(1.95-X)*θ ≥ 0` (coefficient `.056r₂`); then `linarith` with `H ≤ H₊`, `G ≥ G₋`. Slope in `θ` `2.21 | 1.92`; margins `.16 | .63`.
`θ₀`: `degree_coupling` .5 and `√(d/6) ≤ .1826` (`.1826² ≥ .2/6`), resp. `≤ .14`. Only for `q_2 ≠ 0`.

**E5** (45, degree four) `(h₄+g₄+ch)*D.q 4 ≤ K.tail cost 4`, `h₄+g₄ = 8.7+.65 | 11.5+.83`. `M_4 ≤ 8/15*(1-θ₄)*q_4` (by definition of `D.θ₄` if `q_4 ≠ 0`; if `q_4 = 0` from `degree_coupling` .2), `θ₄ ≥ 0`, `cost 4 ≤ (.20X+5.90θ₄)q_4` (`exterior_product_estimates` .7).
Coefficient: `12H+9+8G+J+38.75L₀ - (8/15)(1-θ₄)(14.94+8G+J+36.5625L₀) - 5L₀(.2X+5.9θ₄) - ch`; `θ₄` has slope `(8/15)(…)-29.5L₀ ≥ 9.8`, drop it (`G*θ₄ ≥ 0`, `θ₄ ≥ 0`); `linarith`. Margins `.19 | .24`.

**E6** (30, degree six) `(h₆+1+ch)*D.q 6 ≤ K.tail cost 6`, `h₆ = 19 | 25.5`. E3 with `λ = 66`, `ν = 70`, `2n/(2n+7) = 12/19`. Margins `.57 | .59`.

**E7** (45, degrees `≥ 8`) from E3 and `2n/(2n+7) ≤ 1`: coefficient `≥ H(λ-24)+.03λ-7.02-(85/8)·1.95L₀-ch`. `λ ≥ 104`. (a) `j = 8`: `≥ r₆+.047·104`, `r₆ = 4.06 | 9.5` (margin 15); (b) `j ≥ 10`: `≥ .047λ_j+.047λ_{j-2}` (use `λ_{j-2} ≤ λ_j`); (c) `|K.A j| ≤ .19λ_j` for `j ≥ 8`: `c_j = λ_j+2j-8`, `cA := 16G+52.5L₀+2J ∈ [16.3,16.903] | [20.5,21.278]`,
upper bound `.18(2n-30)-16 ≤ .01(n²+5n)`, lower `K.A j ≥ 16.2-21.278`. So `(K.A j*x 0/8)² ≤ (.047λ_j)²`.

**E8** (25) the numbers for the pairs: `K.A 2 = -2.16-cA`, `K.A 4 = 2.52-cA`, `K.A 6 = 8.64-cA`. `(2.16+cA)²/4 ≤ r₂h₄` (`90.85 ≤ 90.915 | 137.34 ≤ 137.42`), `(1.95(cA-2.52)/8)² ≤ g₄h₆` (`12.291 ≤ 12.35 | 20.91 ≤ 21.16`), `(1.95(cA-8.64)/8)² ≤ r₆·1` (`4.0566 ≤ 4.06 | 9.4896 ≤ 9.5`).

**E9** (90) `stress_even_nonneg`: `0 ≤ (K.Q₂ - ch' - 0.048*β)*D.q 2 - (ch'+21*K.G*lengthVariance x 1)*D.U + (∑' i, K.tail cost (2*i+4)) + ∑' i, K.A (2*i+2)*D.N (2*i+2)`, `ch' = K.P.Vc+K.P.β*K.P.cE+K.P.CZ`.
E2 with `Q i = D.q (2i+2)`, `N i = D.N (2i+2)`, `A i = K.A (2i+2)`, `T i = K.tail cost (2i+4) - ch*D.q (2i+4)`, `C = K.Q₂-ch'-.048β`,
`g = fun i => if i = 0 then r₂*L₂ else if i = 1 then g₄ else if i = 2 then 1 else .047*λ_{2i+2}`, `h = fun i => if i = 0 then 0 else if i = 1 then h₄ else if i = 2 then h₆ else if i = 3 then r₆ else .047*λ_{2i}`, `L₂ = .098d+.036+(.146+.056(X-2))θ`.
`D.U = ∑' i, D.q (2i+4)` is `rfl`; `tsum_sub`, `tsum_mul_left` (R5). `hpair`: `i = 0` by `degree_coupling` .3 and `pair_absorb'` (if `q_2 = 0` then `N_2² ≤ 0`), `i ≥ 1` by .1 and E8/E7(c). `h0`: `q_2 = 0` trivial, else E4. `hdeg`: E5, E6, E7. Pattern: `obtain _ | _ | _ | i := i` and `simp`.

### Group K — `SixSphere/StressCore.lean`, then the target

**K1** (90; split: scalar fields / `quad`+`variance`+`cross` / `C_moment`+`linear`) `(stressCore β D).Admissible u e` for `D = sixHarmonics u x` under (E.1),(E.13), `hβ`.
`β_pos, σ_pos, κ_pos, r_ge, a_nonneg, c_nonneg, add_eq, Dm'_nonneg, η_nonneg`: `norm_num`/`positivity`. `G_pos, L₀_le (.9408β ≤ 2.3466β), Dm'_le (3 ≤ 7.58976), DH_le (12.225 ≤ 16.3), Dp_ne (t < .32)`: C2. `C_moment`: `inverseMomentConstant_table` .4 (`s ≥ .955`, F1). `linear`: X2. `diag`: F1. `mix`: `norm_num` (exactly 0). `cross`: N5. `variance`: N4. `paid`: N2.
`reciprocal`: `1+61/198z+z/18(1-18w/z) = 1+(4/11)z-w` (`field_simp`), and `(1+a)(1-a) ≤ 1` with `a = (4/11)z-w < 1` (`le_div_iff₀`).
`quad`: `Amin = 38.4β`, `ω = 1/10`: `Af+171.5βp_i ≥ (39.58005-1.0976)β`; `1.1·10.91²/38.4 = 3.40966 ≤ 16.3-9.8784-3 = 3.4216`; right disjunct: `11·31.375²·(4T_p/21)/38.4 ≤ .078` from `T_p ≤ .0448·.16·.20 = .0014336` (value `.07701`).

**K2** (70) `stress_comparison`: (STAR) for `(hβ : β = 0.28 ∧ Ke = 0 ∨ β = 0.39 ∧ Ke = 4 ∧ spread x < 0.1176)`, `z = D.z`, `m = D.m`, `e = D.eStar`, `δ = min (x 6) 0.16`.
`core_comparison hu.toIsSmoothLink hu.harmonic hF hs ht (hd) K1`; its right side `≤ stressSum D ≤ -.11δm` (A6, `β/t ≥ 0`, G6). Unfold only `Core.sum`. `linarith` from: G5; N1 times `e ≥ 0`; N2 (`projectionCost = 0`); E9; `0 ≤ (K.H-.10-.13(X-1))*D.rOdd` (`K.H ≥ .3868 > .2235`); C2 for `F₀` times `β` (`1.7131 ≤ 1927247/1125000`, `1.493 z ≤ 2310344/1546875 z`), `F₁`.

**K3** (50) row 1, reals only: `z > 0`, `z ≤ .32`, `0 ≤ δ ≤ .16`, `(1-δ)²/6 ≤ d`, `.1176 ≤ d ≤ .20`, `m = d/z`, `A = 21d/(9+23d)`, (STAR) with `β = .28, Ke = 0` `⟹ False`.
1. `.308A ≥ .0237+.35d`: clear the denominator; `8.05(d-.1176)(.2-d) ≥ 0`, then `.21622d ≥ .023964` (`linarith`).
2. (STAR)·z: `.41804z² + c₁z + N ≤ 0`, `c₁ = -.180332-.034913d+.1988δ`, `N = (.14103072+.308A+.292δ)d-.0133056 ≥ (.16473+.35d+.292δ)d-.0133056`.
3. `L := (1-δ)²/6`: `N ≥ N_L := (.16473+.35L+.292δ)L-.0133056` (product `(d-L)*(.16473+.292δ+.35(d+L)) ≥ 0`).
4. `cb := .187315-.1988δ ≥ -c₁` (as `d ≤ .20`), so `.41804z² - cb z + N_L ≤ 0`; times `1.67216`: `(.83608z-cb)² + 1.67216N_L - cb² ≤ 0`.
5. `1.67216N_L - cb² = .00483026 - .00099185δ - .05882653δ² + .01635001δ³ + .01625711δ⁴ ≥ .00483026-.0001587-.0015060 > 0` (`ring_nf`, `δ² ≤ .0256`, `δ³, δ⁴ ≥ 0`, `linarith`). Margin `.0031`.

**K4** (45) row 2, reals only: `0 < z ≤ .32`, `0 ≤ y = z*e`, `0 ≤ d < .1176`, (STAR) with `β = .39, δ = .16, Ke = 4` `⟹ z < .156 ∧ z+6y < .16 ∧ z/8+1.75y < .0236`.
`.308A·d ≥ .55d²` (`.55(9+23d) ≤ 6.468` for `d < .1199`); (STAR)·z gives `.58227z² + .052413z - .040771dz + .55d² - .080118d - .018533 + 4y ≤ 0`; `z(.1176-d) ≥ 0`, `(d-.0728)² ≥ 0`: `(*) .58227z²+.0476z+4y ≤ .02146`.
`z < .156`: else `z² ≥ .156z` and `(.09083+.0476)·.156 = .02159 > .02146`. Then `z² ≥ .312z-.024336`: `z+6y ≤ z+1.5(.02146-.0476z-.58227z²) ≤ .05345+.6561z ≤ .1558`; `z/8+1.75y ≤ .0156+.0247z ≤ .0195`.

**K5** (60) target. K2 with `β = .28` and K3 (F4) give `d < .1176`. `sq_sub_one_le_spread`: `(x i-1)² ≤ 6d < .84²` (`abs_lt_of_sq_lt_sq`), so `lt_x`, `x_lt`. F4: `δ = .16`. K2 with `β = .39`, K4, C3 (`Z₀ = z+6ze`, `w ≤ z/8+1.75ze`) give `Z₀_lt`, `w_lt`. `hx, hsum` from `h1`, `Antitone` from `hF.antitone`.

**Totals:** 47 lemmas, about 2,200 lines: F 265, A 440, X 145, G 245, C 200, N 195, E 370, K 315 (minus about 200 if X1, E1–E3, F6 come from II.3/II.4).

## 4. Order of work
1. Now, without waiting: F1–F5, F6–F7, A1, A3, A4a, A4b, X1–X3, G1, G4, E1, E2, K3, K4 (all independent of each other except F7←F6,F2,F3; X2,X3←X1).
2. After II.B.45 S4: A2, A5a, A5b, A6. This closes II.5.1.
3. After `Defs/ComparisonCore.lean` (definitions only): C0–C4, N1, N2, G2, G3, E3–E8. After the statements of the chapter lemmas (they exist with `sorry`): N3–N5, G5, G6, E9, K1.
4. After `core_comparison` is stated: K2, K5.

## 5. Where Lean and the paper differ
* The Lean test is `-1/√s` times the paper's array; signs cancel in every quadratic form. `T.c` multiplies `ū/√s`.
* `D.m`, `D.w/D.z` in Lean are the paper's `m`, `x`; the paper's scalar `x = w/z` is not `x`.
* `K.P.CZ`, `K.P.DF`, `K.P.κ` contain `β`; `cD, cE` do not (they are multiplied by `β` in `Core`).
* `21*G*lengthVariance x 1*U` in `Core.sum` replaces the paper's `.40Gd` in `Q_j`.
* `K.H` here is not the paper's `H` of II.5.3 (`u₀ = 0` instead of the exact reciprocal); the paper's row table is not needed.

## 6. Numerical checks (`p2/py/II.5/`, run with `sh run.sh NAME.py`)
* `k3exact.py`: K3, K4, A4b, A5a with the rounded constants exactly as typed here (exact fractions).
* `column.py`: identity of A5a exactly at 200 random points; A4a on a grid `C ≥ 1.4132`; A4b: `𝔅²/(1.3·19χ²) ≤ .81` at `χ = .99`; `χ₀ ≥ .9921` on 200,000 admissible `(s,t,B)`; `max (a+p)²x = .61152`.
* `misc.py`: A2 bookkeeping (exact), F2–F3 on 100,000 random `x`, series inequalities of G2, square completion of K3 (exact).
* `exact.py`, `consts.py`: all constants of C1, C2 as fractions. `mix = 0` exactly.
* `checks.py`: N1–N5, X2, X3, G3, G4, G6, F5 at the worst corner of their full boxes.
* `e2cert.py`, `even_final.py`: E4–E8 at all corners, `β`-rows separately.
* `rows.py`: K3, K4 with exact coefficients; brute force on a grid of (STAR).
* `core_test.py`, `core_test2.py`: 60,000 random data sets each (seven numbers `x`, `z, e, q_j, r_o, θ, θ₄, M_j`, worst sign and size of `N_j`), subject only to the inequalities of the chapter lemmas: `Core.sum` + gains `≥` left side of (STAR); smallest difference `1.6e-4`, no violation.

| inequality | margin |
|---|---|
| A4a `C ≥ 1.3`; A4b | `.113`; `19 %` |
| F5 (relative); G6 `.1135 ≥ .11` | `7.8 %`; `.0035` |
| X2 `68.93 ≤ 70`; X3; G3 `11.80 ≤ 12`, `6.191 ≤ 6.2` | `1.07`; `.0047`; `.2`, `.0088` |
| G4 `.71499 ≥ .71`, `.6734 ≥ .65`, `.04779 ≤ .048`, `.11469 ≤ .1148` | `.005, .023, .0002, .0001` |
| N1; N2; N3 (`.8529 ≥ .85`); N4 (`22.323 ≤ 22.4`); N5 (`.68392 ≤ .685`) | `1.13`; `.10`; `.0029`; `.077`; `.0011` |
| `quad` (`38.482 ≥ 38.4`; `3.4097 ≤ 3.4216`; `.07701 ≤ .078`) | `.082; .012; .001` |
| E4; E5; E6; E7; E8 (rows `.28` / `.39`) | `.16 / .63`; `.19 / .24`; `.57 / .59`; `15`; `.003` |
| K3 (min of (STAR) `.0130` at `d = .1176, δ = .16, z = .198`) | `.0031` (discriminant form) |
| K4 `Z₀ ≤ .1558`, `w ≤ .0195` | `.004`, `.004` |

## 7. Risks
1. **`core_comparison` as planned in II.3 is the largest dependency.** If its form changes (names `tail, sum, cost, oddReserve, diagSquare, stressSum, P.η`), adapt only G2, G3, G5, C2, E3, K1, K2.
2. K2 is a `linarith` with about 25 atoms. Before it, `set`/`generalize` the values of `K.G, K.H, K.meanCoeff, K.Q₂`, the two `tsum`s, `D.U`, `lengthVariance x 1`; never let `ring_nf` unfold `Core.sum` twice. `D.m` must stay an atom (not `spread x/D.z`).
3. `1/x i - 1` with `x i = 0` is `-1`, not `0`: always go through F1.
4. `if`-functions `g, h` in E9: prove `Summable (g i * Q i)`, `Summable (h i * Q i)` with `(summable_nat_add_iff 4).1`; after the shift the `if`s are gone and the term is `.047*λ*Q` with `λ_{2i} ≤ λ_{2i+2}` (R5). Do not try to bound `g 0 = r₂*L₂(θ)` (there is no upper bound for `θ`).
5. The margin of row 1 is `.013`; any change of `β, σ, κ` or of the constants `.71, .65, .11` needs `rows.py` again.
6. Numeral casts `((6:ℕ):ℝ)`, `hShift 6 = 6.25` (`norm_num [hShift]`), as in `EightColumns.lean`.

## 8. Status (added by the orchestrator)
Everything of this chapter is DONE: `StressFrame, OddGap, StressColumn, StressScalar, StressRows, StressMean, StressDiagonal, AxisEnergy, StressGain, CoreEven, StressEven, StressCore`
(the target `spreadBounds_of_reducedBounds` is at the end of `lib/P2/StressCore.lean`). A prover for this chapter only checks that these files compile without `sorry` and returns.
