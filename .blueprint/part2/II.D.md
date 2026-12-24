# Plan II.D — `lastSums_nonpos` (the two last inequalities)

Paper: main.tex 3728–4177 (II.D), notation 2312–2330. **No Lean was run.** Names marked ✔ were found by grep in the repository; names marked [II.3], [B1], [B2], [B3], [B45], [C2] are planned in
`plans/II.3.md`, `II.B.1.md`, `II.B.2.md`, `II.B.3.md`, `II.B.45.md`, `II.C.2.md`. `plans/II.4.md` did not exist when this was written; `II.5.md` appeared at the end. See §3.1 for what is shared.

## 0. Target and verdict

File `D:/27621/lean/HarmonicMap/HarmonicMap/SixSphere/LastTests.lean`:
```lean
theorem lastSums_nonpos {k : ℕ} (hk : 7 ≤ k) {u : 𝔼 6 → 𝔼 k} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) (h17 : (sixScalars u x).SpreadBounds)
    (h20 : ∀ τ : ℝ, τ = 0.030 ∨ τ = 0.0475 ∧ spread x < 0.08 → 0 ≤ testTrace u e x (sevenTest τ x)) :
    (0.08 ≤ spread x → lastSumI x (sixScalars u x).z ≤ 0) ∧ (spread x < 0.08 → lastSumII x (sixScalars u x).z ≤ 0)
```
**Verdict: TRUE exactly as stated** (given the planned lemmas it uses). No constant of `lastSumI`, `lastSumII` is wrong. Smallest final margins: `.00078` (row I, constant term), `.0015` (row II), and `0` for the coefficient `2.186` of `T/z` in row II (exact, `3.014 - .828`).
`hk` is not used (rename `_hk` if the linter complains; the glue in `Statement.lean` passes it by position). Of `h13` only `mean_lt` (`B/s < .0036`) is used. Of `hu` only `hu.toIsSmoothLink` and `hu.harmonic` are used; stability enters through `h20`.

**Route.** Not the paper's bookkeeping: the core inequality [II.3 §4] with explicit rational constants for the two rows. Differences from the paper (all shorter):
1. (E.JW) is proved by inserting ONE explicit symmetric function `f` (not the pointwise maximum), so `L_ij, D_ij, 𝒲', U, A'` do not appear;
2. degree four needs neither (E.ZD) nor `θ₄`: the bound `contractionCost u j ≤ 17/8 x₀ n_j` suffices at every `j ≥ 4`;
3. the square root in (E.AX) is replaced by `(√B + √(4n₂/3))² ≤ 4B + (16/9) n₂`; then no term `√(e q)` occurs, and `σ = 6` can be kept (II.3 §7.2 proposed `5.8`);
4. (E.D5) is the constant `CZ` of the core.

## 1. Notation

`𝔼 n = EuclideanSpace ℝ (Fin (n+1))`, `μ = sphereMeasure (𝔼 6)`, `V = normalizedHarmonic u`, `A = firstHarmonic u = √s • V`, `D = sixHarmonics u x`, `s = D.s = firstHarmonicMass u`, `t = D.t = linkEnergy u - 6`, `B = ‖sphereAverage u‖²`,
`z = D.z = t/s`, `w = D.w = (1-s)/s`, `e_* = D.eStar = B/t`, `m = D.m = d/z`, `d = spread x`, `v = D.vStar`, `R₀ = 1 + 6 e_*`, `Z₀ = z R₀`, `A_* = spreadGain x`, `R = pairRatio x`.

| paper | Lean |
|---|---|
| `τ₁` | `(LastRow).τ`, the argument of `sevenTest`. NOT `TestCoeffs.τ` (which is `(4+ε)/D_c = 8/27`) |
| `p_i = τ₁(1/x_i - 1)` | `(sevenTest τ x).p i`; `x_i p_i = τ(1 - x_i)` as `x_i > 0`; `b_i = a + p_i = .6 + p_i` |
| `T = ∑ x_i p_i²` | `correctionMass τ x`, equal by `rfl` to `(sevenTest τ x).correction x` ([II.3] def) |
| `x` (line 1350) | `D.w / D.z` |
| `‖(aA+Z)ξ ∧ z_o‖²/s` | `oddReserve u e T` ([II.3] def): `∫ (‖rotMap ξ‖²‖oddPart u ξ‖² - ⟪rotMap ξ, oddPart u ξ⟫²)`, `rotMap u e T ξ = V (sourceDiag e (a + p) ξ)`; the factor `1/s` is inside |
| `α_i z_ij` | `cubicEntry u e i j` ([B2]) |
| `P_3` | `9 * weightedPair u 1 / t` (never `D.N 1`, which is 0) |
| `h_ij`, `R_ij` | `XY/((X+2Y)(Y+2X))`, `4XY/(X+Y)²` |

Junk values: here all `x_i > .16`, `z > 0`, `t > 0`, `s > 0`, so there is no `0/0`, except `d = 0` (row II): then all `x_i = 1`, every double sum with the factor `(x_i-x_j)²` is `0`, `pairRatio x = 1` is multiplied by `spread x = 0`.

## 2. The argument

**Step 0: two rows of constants.** New file `HarmonicMap/Defs/LastRows.lean` (name must not match `SixSphere*`; imports `Defs/ComparisonCore`).
```lean
/-- The constants of one row of the table in II.D (`main.tex` lines 3737–3743). -/
structure LastRow where   -- one field per line with a docstring
  (β τ κ C Dm' cD cE DF CZ Vc δ lo hi dm Tm : ℝ)
/-- Row I, for `.08 ≤ d`. -/
noncomputable def rowI : LastRow := ⟨0.425, 0.030, 11.8, 0.078, 2.87, 0.89, 0.87, 10.17, 0.0868, 0.154, 0.00275, 0.16, 1.84, 0.1176, 0.00407⟩
/-- Row II, for `d < .08`. -/
noncomputable def rowII : LastRow := ⟨0.48, 0.0475, 14, 0.074, 2.6, 0.38, 1.067, 10.16, 0.0876, 0.144, 0.0042, 0.307, 1.693, 0.08, 0.0037⟩
/-- `CoreParams` of a row; `ρ₀, ρ₁` keep the reciprocal exact. -/
noncomputable def LastRow.params (R : LastRow) (D : SixHarmonics) : CoreParams where
  β := R.β;  ρ₀ := 1 / (1 - 13/54 * D.z);  ρ₁ := D.t / (1 - 8/27 * D.t) / (18 * (1 - 13/54 * D.z));  σ := 6;  κ := R.κ;  C := R.C;  Dm' := R.Dm'
  Df := 58.25;  η := R.τ;  cD := R.cD;  cE := R.cE;  DF := R.DF;  CZ := R.CZ;  Vc := R.Vc
noncomputable def LastRow.core (R : LastRow) (x : Fin 7 → ℝ) (D : SixHarmonics) : Core := ⟨sevenTest R.τ x, R.params D, D⟩
/-- What is known about the scalars in the range of a row. -/
structure LastRow.Region (R : LastRow) (D : SixHarmonics) : Prop where
  z_pos : 0 < D.z;  z_le : D.z ≤ 0.16;  t_pos : 0 < D.t;  t_le : D.t ≤ D.z;  s_ge : 0.9769 ≤ D.s;  s_le : D.s ≤ 1;  w_nonneg : 0 ≤ D.w;  w_le : D.w ≤ 0.0236
  e_nonneg : 0 ≤ D.eStar;  Z₀_le : D.Z₀ ≤ 0.16;  B_le : D.B ≤ 0.0036;  sum_x : ∑ i, D.x i = 7;  lo_le : ∀ i, R.lo ≤ D.x i;  le_hi : ∀ i, D.x i ≤ R.hi
  spread_le : spread D.x ≤ R.dm;  corr_le : correctionMass R.τ D.x ≤ R.Tm
  v_nonneg : 0 ≤ D.vStar;  v_le : D.vStar ≤ 1;  q_nonneg : ∀ j, 0 ≤ D.q j;  U_nonneg : 0 ≤ D.U
```
Most lemmas are stated for `(hR : R = rowI ∨ R = rowII)`; first line `rcases hR with rfl | rfl`, then `norm_num [rowI]`.

Values of the core for `T = sevenTest τ x` (checked, `rows.py`): `T₀ = .756`, `A' = .36`, `h₀ = .144`, `b₂ = .36`, `L = 24.3`, `T.τ = 8/27`, `δ_z = 13/54`, `α = 4`, `Ds = 0`, `Tf = 93.825`, `K₁ = 8.4`, `ρ = 1.4`, `KZ = 28`, `Pc = 37.5`, `Yc = 31.25`, `C₁ = Dc = 13.5`, `Dp t = 13.5 - 4t`;
`G = .36 + β(.756 - 7τ)`, `L₀ = .36β`, `J_* = 2.592β`, `Lc = 58.125β`, `W = 18.9β + 16G + 5.4`, `DH = 12.042β`, `Dm = 52.56β/7`, `Af = 41.721875β - Dm'`,
`F₀ = 4ρ₀ - 2.898 - (.576/27) z`, `F₁ = 2.268 + .042 z`, `H = β((24.3 + .288 z + 1.728 (w + z/18) + .756 d)/18 + 4ρ₁) + .02 d`.

| | G | L₀ | J_* | Lc | W | DH | Dm | Af | `β cE` | `β cD` |
|---|---|---|---|---|---|---|---|---|---|---|
| I | .59205 | .153 | 1.1016 | 24.703125 | 22.9053 | 5.11785 | 3.19114.. | 14.861796875 | .36975 | .37825 |
| II | .56328 | .1728 | 1.24416 | 27.9 | 23.48448 | 5.78016 | 3.60411.. | 17.4265 | .51216 | .1824 |

**Step 1: what is added.** Write `odd = oddReserve u e T`, `diag = diagSquare u e x T`, `tr = testTrace u e x T ≥ 0`.
* (a) `core_comparison` [II.3]: `K.sum cost + β(26.25 odd - diag)/t + βτ(7(1+(1+w)m) + 6(m - (1-x₆) w/z)) ≤ stressSum D - β tr/t`, `cost j = contractionCost u j / t`.
* (b) `third_harmonic_core` [B2, E1]: `stressSum D + .308(1-A_*) m + 11.7(6/13 q₃ - M₃) - 3.96 WP₁/t ≤ 0` (`1.16 m = (.852 + .308A_*) m + .308(1-A_*) m`).
* (c) **(E.JW)**, lemma J9: `(.1 d R + 1.52(τ/c) d + .828 T)/z ≤ 26.25β odd/t + .308(1-A_*)m + 11.7(6/13 q₃ - M₃) - 3.96 WP₁/t`, `c = 1 + hi` (`2.84`, `2.693`).
* (d) diagonal, lemma M3: `β diag/t + 6βτ(1-x₆)(w/z) ≤ (a_T T + a_d d)/z + c₀ + c_T T + .114 q₂ + .285 e_*`, with `(a_T, a_d, c₀, c_T) = (2.669, .01157, .00358, 2.17)` in I and `(3.014, .0328, .0053, 2.45)` in II.
* (e) lemma M2: `K.sum cost ≥ βF₀ - .66 + (.852 + .308A_* - .02z - βF₁) m - δ + .285 e_* + .114 q₂`.
Adding (a)–(e) and dropping `7βτ w m ≥ 0`, all of `e_*, q₂` cancels and **row_total** (M4) results:
`β(4/(1-(13/54)z) - 2.898 - (.576/27)z) - .66 + (.852+.308A_*-.02z-β(2.268+.042z))(d/z) - δ + βτ(7+13 d/z) + (.1dR + 1.52(τ/c)d + .828T)/z - (a_T T + a_d d)/z - c₀ - c_T T ≤ 0`.
* (f) lemma S11: row_total implies `lastSum ≤ 0`; every coefficient of `lastSum - (left side)` is `≤ 0` (table in S11).

**Step 2: (E.JW).** Let `b_j = a + p_j`, `P ξ = rotMap ξ = ∑ b_i ξ_i V e_i`, `z_o = oddPart u`, `Y_ij = cubicEntry u e i j`.
* For numbers `ψ_ij` pointwise `|P|²|z_o|² - ⟨P,z_o⟩² ≥ ∑_{i,j} [(b_iξ_i x_i ζ_j - b_jξ_j x_j ζ_i) ψ_ij - x_ix_jψ_ij²/2]`, `ζ_i = ⟨z_o, V e_i⟩` (J1). Take `ψ_ij = √s γ_ij ξ_iξ_j`, `γ` antisymmetric, integrate; `∫ ξ_iξ_j²⟨z_o, A e_i⟩ = Y_ij + s x_i/63` (`i ≠ j`), `∫ ξ_i²ξ_j² = 1/63`:
  `odd ≥ (s/63) ∑_{ij} x_ix_j(γ_ij(p_i-p_j) - γ_ij²/2) - 2∑_{ij} γ_ij b_j x_j Y_ij` (J3).
* `γ_ij = -(x_i-x_j) f_ij`, `f` symmetric; add `cubic_square_completion` [B2, D6] with `F_ij = 1 - φ_ij`, `φ_ij = M' x_j b_j f_ij`, `M' = 52.5β/3.96`, `l = A_*`. All `Y_ij` cancel against `3.96 WP₁ = 3.96∑(x_i-x_j)Y_ij`. With `rowCost_one`, `rowCost_one_sub` [B2, R2, R3]:
  `26.25β odd + .308(1-l)sd + 11.7(6/13 DM₃ - WM₃) - 3.96 WP₁ ≥ s[.308(3-2l)²/3 · d H_* + ∑_{ij} pairTerm β τ l x_i x_j b_j f_ij]` (J4).
* For one pair `X ≥ Y` with `f = (.985τ/(XY) + .132/(X+Y))/1.432` (J5, J6): sum of the two terms `(i,j),(j,i)` plus their share of `H_*` is `≥ (2/98)(X-Y)²[.1·4XY/(X+Y)² + .38·4τ/(X+Y) + 1.45·4τ²/(XY)]`.
* Sums (J8): `∑_{ij}(x_i-x_j)²·4x_ix_j/(x_i+x_j)² = 98dR`; `∑_{ij}(x_i-x_j)²/(x_i+x_j) ≥ 98d/c`; `∑_{ij}(x_i-x_j)²·4τ²/(x_ix_j) = 56T`. So `gain = .1dR + 1.52(τ/c)d + (1.45·56/98 = .82857)T`.

**Step 3: diagonal square.** (E.AX): `7∫|∇u|²⟨ξ,b⟩² ≥ 8 - 2|Ab|² - 8(4B + (16/9)n₂)` for `|b| = 1` (CU1). Hence `G_i = ∫|∂_{e_i}u|² ≤ 1/7 + t/2 + (5/7)s x_i + (20/7)(4B+(16/9)n₂)`, and (CU3, `r = 6`, `k_Z = 14/9`)
`diag ≤ T[5.5 + 5(1-s) + (49/9)(1/7 + t/2 + (20/7)(4B+(16/9)n₂)) + (7/4)(t+6B)] + (272/9) s τ² d`. Divide by `t` (`1/t = (1+w)/z`, `(1-s)/t = w/z`, `s/t = 1/z`):
`diag/t ≤ T[(113/18)/z + (203/18)(w/z) + 161/36 + (1309/18)e_* + (2240/81)q₂] + (272/9)τ²d/z`. Finally `w/z ≤ 1/18 + (4/3)e_* + (5/9)q₂` ([II.3] E5, all other terms have the good sign).

**Step 4: `K.sum`.** `H - .10 - .13(x₀-1) ≥ 0` and `r_o ≥ 0`. Mean: `meanCoeff - κtR₀ - 6 - βcE ≥ 6δ + .285` (S4). `projectionCost ≤ δR₀ = δ + 6δe_*` (S5). `Vc + βcE + CZ + .114 ≤ .86` (I: `.72455`, II: `.85776`), and
`(Q₂ - .86)q₂ - (.86 + 21G Var₁)U + ∑ tail + ∑ A N ≥ 0` (M1): with `q_j` at even `j`, use `A_jN_j ≥ -(u_j q_j + v_j q_{j+2})` with
`j = 2`: `u = 14.6 L₂`, `v = 8.9`, `L₂ = .098d + .036 + (.146+.056(x₀-2))θ`; `j = 4`: `u = .7, v = 23`; `j ≥ 6`: `u = v = .044λ_j`, and the coefficient of `q_j` in the rest is `≥ u_j + v_{j-2}`:

| need | row I has | row II has |
|---|---|---|
| `Q₂ - .86 ≥ 14.6L₂` (if `q₂ ≠ 0`; `θ ≥ .30`, `.42`) | margin `.320` | `.267` |
| degree 4: `≥ .7 + 8.9 = 9.6` | `9.717` | `10.837` |
| degree 6: `≥ .044·66 + 23 = 25.904` | `28.07` | `31.33` |
| degree `j ≥ 8`: `≥ .044(λ_j+λ_{j-2})` | margin `≥ 28.9` with the crude bound | `≥ 34.8` |
| `A₂² ≤ 4·8.9·14.6 = 519.76` | `478.3` | `516.79` |
| `(A₄x₀/4)² ≤ 4·.7·23 = 64.4` | `62.52` | `58.39` |
| `|A₆|x₀/8 ≤ .044·66 = 2.904` | `2.546` | `2.526` |

## 3. Lemmas

All files: `module`, `public import …`, `@[expose] public section`, `namespace HarmonicMap`, `open MeasureTheory Metric`, `open scoped ContDiff RealInnerProductSpace`, local notation `𝔼`. `variable {k : ℕ} {u : 𝔼 6 → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}`.

| file | lemmas | lines | needs |
|---|---|---|---|
| `Defs/LastRows.lean` | 5 definitions | 90 | `Defs/ComparisonCore` |
| `SixSphere/CoreUses.lean` | CU1a–CU1d, CU2, CU3a–CU3c | 305 | shared with II.5; if II.4/II.5 already have them, use those |
| `SixSphere/OddReserve.lean` | J1–J9 | 560 | [B2] D4b, D6, D8, R2, R3; [II.3] defs, F2 |
| `SixSphere/LastScalar.lean` | S1–S12 | 560 | `Defs/LastRows` only |
| `SixSphere/LastAdmissible.lean` | A1–A7 | 370 | S, CU, [II.3] F2, S3b |
| `SixSphere/LastTests.lean` | M1–M4, target | 340 | all |

Groups CU, J, S are independent of each other. Inside S everything is independent (after S2). Total 41 lemmas (CU 8, J 9, S 12, A 7, M 5 with the target), about 2,225 lines; 1,920 if CU comes from II.5.

### 3.1 CoreUses (shared). The scripts of the II.4 planner use the trivial `D_f = 85.75`, so II.4 may NOT need (E.AX). II.5 and II.D do. Grep for these statements first; prove them once. Overlap with `plans/II.5.md`:

| here | II.5.md | remark |
|---|---|---|
| CU1d | X1 | X1 has `8(5B + (5/3)(1-s-B))`. **II.D needs the version with `degreeMass u 2`**: with `1-s-B` in place of `n₂` the constant of row I grows by `.0025`, more than the margin `.00078`. CU1d also serves II.5 (`n₂ ≤ 1-s-B ≤ .0443`: X2 `68.98 ≤ 70`, X3 `.5691 ≤ .57`), so prove only CU1d |
| CU2 | X2 (scaling step) | same argument |
| CU3a, CU3b, CU3c | X3, G2, G1+G3 | state them for general `T` with `∑ x_i p_i = 0`, as here; G2, G3 are the case `stressTest` |
| S10 `pairing_ge`, `tsum_absorb` | E1, E2 `even_absorb` | equivalent; use one of them (with `even_absorb`: `C = K.Q₂ - .86`, `g i = u i`, `h (i+1) = v i`) |
| S9 generic step | E3 `tail_ge` | E3 is enough for S9 |
| M1 | E9 | same proof, other numbers; here without `θ₄` |

**CU1a** (45, abstract, `Analysis/HarmonicLadder.lean` style; independent)
```lean
theorem HarmonicLadder.normSq_proj_one_mul_le {𝓗} … {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection] {m : 𝓗 →L[ℝ] 𝓗} (hm : HarmonicLadder 6 H m) (U : 𝓗) :
    ‖(H 1).starProjection (m U)‖ ^ 2 ≤ 4 / 7 * ‖(H 0).starProjection U‖ ^ 2 + 16 / 63 * ‖(H 2).starProjection U‖ ^ 2
```
 `q := (H 1).starProjection (m U)`; `obtain ⟨p, hp, r, hr, hpr, hid⟩ := hm.succ 0 q hq` (`m q = p + r`, `9‖p‖² = ‖q‖² + 5‖r‖²` after `push_cast`). `‖q‖² = ⟪q, m U⟫ = ⟪m q, U⟫ = ⟪p, U⟫ + ⟪r, U⟫` and `⟪p, U⟫ = ⟪p, (H 2).starProjection U⟫` ([B1] Q0), so `‖q‖² ≤ ‖p‖ n₂ + ‖r‖ n₀`.
 `7‖r‖² ≤ ‖q‖²`: `sq_le_of_adjoint` ✔ with `n = ‖m r‖`, `C = 1/7`, `hm.zero r hr` (as in `down_one_le` ✔). Hence `‖p‖² ≤ (4/21)‖q‖²`. AM–GM: `‖r‖n₀ ≤ (7/8)‖r‖² + (2/7)n₀²`, `‖p‖n₂ ≤ (63/32)‖p‖² + (8/63)n₂²`
 (squares `(√(7/8)r - √(2/7)n₀)²`; give `nlinarith [sq_nonneg (7*‖r‖ - 4*n₀)]`, `nlinarith [sq_nonneg (63*‖p‖ - 16*n₂)]`: `7²/56 = 7/8`, `16/56 = 2/7`; `63²/2016 = 63/32`, `16²/2016 = 8/63`). Sum: `‖q‖² ≤ (1/8 + 3/8)‖q‖² + …`; `linarith`.

**CU1b** (25) → CU1a. For `g : 𝔼 6 → ℝ`, `hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ`, `‖b‖ = 1`: `harmonicComponentSq 6 1 (fun ξ => ⟪(ξ : 𝔼 6), b⟫ * g ξ) ≤ 4/7 * harmonicComponentSq 6 0 g + 16/63 * harmonicComponentSq 6 2 g`.
 `harmonicComponentSq_eq_normSq` ✔ (`Sphere/CurrentOperator.lean`); class of the product `= sphereMul 6 b (hm.toLp g)` a.e. by `sphereMul_toLp` ✔ (`Sphere/QuadraticMoment.lean`), `harmonicProj_of_ae_eq` ✔; `sphere_harmonicLadder hb` ✔.

**CU1c** (10) `hg` as above: `14 * (∫ ξ, g ξ ^ 2 ∂μ) - 14 * harmonicComponentSq 6 0 g - 8 * harmonicComponentSq 6 1 g ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂μ`. `integral_gradNormSq_ge_degrees hg` ✔ plus `22 *` `sum_harmonicComponentSq_le hg 4` ✔ (both proved in `SixSphere/OmittedColumns.lean`; same use at the end of `linear_mul_height_gap` ✔), `harmonicComponentSq_nonneg` ✔ at 2 and 3, `linarith`.

**CU1d** (65) → CU1b, CU1c. (E.AX)
```lean
theorem energy_linear_ge (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼 6} (hb : ‖b‖ = 1) :
    8 - 2 * ‖firstHarmonic u b‖ ^ 2 - 8 * (4 * ‖sphereAverage u‖ ^ 2 + 16 / 9 * degreeMass u 2) ≤ 7 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2 ∂μ
```
 `h_α ζ := ⟪ζ, b⟫ * u ζ α = (0 + ⟪ζ, b⟫) * ⟪u ζ, EuclideanSpace.single α 1⟫`. (i) `integral_gradNormSq_linear_mul_height hu hharm b 0 (EuclideanSpace.single α 1)` ✔ (`SixSphere/LinearHeight.lean`; gives smoothness too): energy of `h_α` `= ∫ (u_α)²(⟪ξ,b⟫²|∇u|² + 1 - ⟪ξ,b⟫²)`.
 (ii) Sum over `α`: `∑(u ξ α)² = 1`, `∫⟪ξ,b⟫² = 1/7` (`sphere_inner_moment` ✔): total energy `= ∫|∇u|²⟪ξ,b⟫² + 6/7`; `∑_α ∫ h_α² = 1/7`.
 (iii) `∑_α harmonicComponentSq 6 0 h_α = ‖∫⟪ξ,b⟫•u‖² = ‖A b‖²/49` (`harmonicComponentSq_zero` ✔, `firstHarmonic_apply` ✔). (iv) CU1b summed: `∑_α harmonicComponentSq 6 1 h_α ≤ 4/7 B + 16/63 degreeMass u 2` (`harmonicComponentSq_zero`: `∑_α (∫u_α)² = B`; `degreeMass` unfolds).
 CU1c summed: `6/7 + ∫|∇u|²⟪ξ,b⟫² ≥ 2 - (14/49)‖A b‖² - 8(4/7 B + 16/63 n₂)`; multiply by 7.

**CU2** (25) `theorem isLinearBound_of_unit {r c₀ Df : ℝ} (hr : 2 ≤ r) (h : ∀ b : 𝔼 6, ‖b‖ = 1 → c₀ ≤ 7 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2 ∂μ) (hD : 12.25 * r - (r - 2) * c₀ ≤ Df) : IsLinearBound u r Df`.
 `b = 0`: `simp`. Else `b = ‖b‖ • b'`, `real_inner_smul_right`, `integral_const_mul`, `∫⟪ξ,b⟫² = ‖b‖²/7`; `nlinarith` is not needed: multiply `h b'` by `(r-2)‖b‖²/7 ≥ 0`.

**CU3a** (25) → CU1d: `∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ ≤ 1/7 + (linkEnergy u - 6)/2 + 5/7 * (s * x i) + 20/7 * (4*B + 16/9 * degreeMass u 2)`. `conformalField_stress hu hharm (e i)` ✔ (`d = 6`: `2G_i + 5∫|∇u|²ξ_i² = E`), `‖A e_i‖² = s x_i` (`hF.inner_firstHarmonic i i`). `linarith`.

**CU3b** (50) for `T` with `∑ i, x i * T.p i = 0`, `L := corrMap u e T` (`L (e i) = T.p i • V (e i)`, [II.3] F1):
`∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) L ξ ∂μ ≤ -(s/7) * ∑ i, (x i * T.p i)^2 + 7/8 * (linkEnergy u - 6 + 6*B) * T.correction x`.
 `(integral_currentPairing_clm_bounds hu.contDiffOn L e).2` ✔: `⟪A e_i, L e_j⟫ = if i = j then √s x_i p_i else 0`, so the squared trace is 0 and the double sum is `s∑(x_ip_i)²`. For `b = L (e i)`: `∑'(j+7) hC_{j+2}(⟪u,b⟫) = ∑'(j+2)hC + 5∑'hC ≤ (2R + .1X) + 5R ≤ (7/8)(8R+X) ≤ (7/8)‖b‖²(t+6B)`,
 `R = residualMass u b`, `X = residualExcess u b`: `tsum_degree_mul_le` ✔, `residual_le_total` ✔, `hasSum_degree_tail` ✔ + `harmonicComponentSq_inner` ✔ + `integral_component_eq` ✔ (`∑' hC_{j+2} = R`), `residualExcess_nonneg` ✔ (all in `Link/DegreeMass.lean`, `Link/Residual.lean`). Pull the finite sum over `i` out with `Summable.tsum_finsetSum`. `‖L e_i‖² = x_ip_i²`.

**CU3c** (60) → CU3a, CU3b
```lean
theorem diagSquare_le (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) {T : TestCoeffs}
    (hr : 1 ≤ T.r) (hk : T.r - 1 ≤ 4.5 * T.kZ) (h0 : ∑ i, x i * T.p i = 0) :
    diagSquare u e x T ≤ T.correction x * ((1 + 0.75 * T.r) + (T.r - 1) * (1 - firstHarmonicMass u)
        + 2.25 * T.kZ ^ 2 * (1/7 + (linkEnergy u - 6)/2 + 20/7 * (4 * ‖sphereAverage u‖ ^ 2 + 16/9 * degreeMass u 2)) + (4.5 * T.kZ - (T.r - 1)) * (7/8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2)))
      + firstHarmonicMass u / 7 * ((T.r - 1) + 11.25 * T.kZ ^ 2 - (4.5 * T.kZ - (T.r - 1))) * ∑ i, (x i * T.p i) ^ 2
```
 First `YV_i = ∫⟪u, V e_i⟫² ≤ s x_i²/7 + x_i(1-s)`: `u = Aξ + (u - Aξ)`, orthogonality and `∫‖u-Aξ‖² = 1-s` (inner step of [II.3] F7; export it). Then termwise `p_i² YV_i`, `x_ip_i² G_i` (products with `sq_nonneg (T.p i)`, `x i ≥ 0`), `Finset.sum_le_sum`, CU3b times `4.5k_Z-(r-1) ≥ 0`.

### 3.2 Group J, `SixSphere/OddReserve.lean`

**J1** (50, abstract, independent)
```lean
theorem exterior_sum_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : Fin 7 → F} {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i)
    (hg : ∀ i j, ⟪g i, g j⟫ = if i = j then x i else 0) (c : Fin 7 → ℝ) (z : F) (ψ : Fin 7 → Fin 7 → ℝ) :
    ∑ i, ∑ j, ((c i * x i * ⟪z, g j⟫ - c j * x j * ⟪z, g i⟫) * ψ i j - x i * x j * ψ i j ^ 2 / 2) ≤ ‖∑ i, c i • g i‖ ^ 2 * ‖z‖ ^ 2 - ⟪∑ i, c i • g i, z⟫ ^ 2
```
 `ζ i := ⟪z, g i⟫`. Termwise, `E = c_ix_iζ_j - c_jx_jζ_i`: `Eψ - x_ix_jψ²/2 ≤ E²/(2x_ix_j) = (c_i²x_i·ζ_j²/x_j + c_j²x_j·ζ_i²/x_i)/2 - c_iζ_i·c_jζ_j` (first step: `(E - x_ix_jψ)² ≥ 0` divided by `2x_ix_j`; second: `field_simp; ring`).
 Sum (`Finset.sum_comm`, `Finset.sum_mul_sum`): `(∑c_i²x_i)(∑ζ_j²/x_j) - (∑c_iζ_i)²`. `‖∑c_i•g_i‖² = ∑c_i²x_i`, `⟪∑c_i•g_i, z⟫ = ∑c_iζ_i` (`sum_inner, inner_sum, real_inner_smul_left, hg`); Bessel `∑ζ_j²/x_j ≤ ‖z‖²`: `0 ≤ ‖z - ∑(ζ_j/x_j)•g_j‖²` (= last part of [II.3] F2).

**J2** (25) → [B2] D8. `theorem integral_cubic_oddPart (hu : IsSmoothLink 6 k u) (hF) (hs) {i j : Fin 7} (hij : i ≠ j) : ∫ ξ, ⟪(ξ:𝔼 6), e i⟫ * ⟪(ξ:𝔼 6), e j⟫ ^ 2 * ⟪oddPart u ξ, firstHarmonic u (e i)⟫ ∂μ = cubicEntry u e i j + firstHarmonicMass u * x i / 63`.
 `oddPart u ξ = u ξ - evenPart u ξ`; `∫ ⟪ξ,e i⟫⟪ξ,e j⟫²⟪evenPart u ξ, w⟫ = 0` by `sphere_integral_eq_zero_of_odd` ✔ (`Sphere/Moments.lean`; `evenPart u (-ξ) = evenPart u ξ` by `simp [evenPart, add_comm]`). Then `integral_cubic_link` [B2, D8].

**J3** (100; split pointwise 40 / integral 60) → J1, J2
```lean
theorem oddReserve_ge (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (hx : ∀ i, 0 < x i) (T : TestCoeffs)
    {γ : Fin 7 → Fin 7 → ℝ} (hγ : ∀ i j, γ j i = -γ i j) :
    firstHarmonicMass u / 63 * ∑ i, ∑ j, x i * x j * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2) - 2 * ∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j ≤ oddReserve u e T
```
 J1 at each `ξ` with `g i = V (e i)`, `c i = (T.a + T.p i) * ⟪ξ, e i⟫`, `z = oddPart u ξ`, `ψ i j = √s * γ i j * (⟪ξ,e i⟫ * ⟪ξ,e j⟫)`; `rotMap u e T ξ = ∑ c i • V (e i)` (unfold `sourceDiag`, `map_sum`). `√s * ⟪z, V w⟫ = ⟪z, A w⟫` (`V = (√s)⁻¹ • A`), `√s² = s`.
 Pointwise summand `(i,j)`: `γ_ij[(a+p_i)x_i·(ξ_jξ_i²⟪z,Ae_j⟫) - (a+p_j)x_j·(ξ_iξ_j²⟪z,Ae_i⟫)] - (s x_ix_jγ_ij²/2)·(ξ_i²ξ_j²)`. Integrate: `integral_mono` (both sides continuous: `integrable_sphere_of_continuous` ✔, `continuous_sphere_restrict` ✔ for `u` and `u ∘ neg`), `integral_finsetSum` twice, `integral_sub`, `integral_const_mul`.
 `i ≠ j`: J2 for `(j,i)` and `(i,j)`, `sphere_inner_sq_mul_inner_sq` ✔ gives `∫ξ_i²ξ_j² = 1/63`; value `(s/63)x_ix_j(γ(p_i-p_j) - γ²/2) + γ_ij(a+p_i)x_iY_ji - γ_ij(a+p_j)x_jY_ij`. `i = j`: `γ_ii = 0` (`hγ`), both sides 0.
 Last: `∑∑γ_ij(a+p_i)x_iY_ji = -∑∑γ_ij(a+p_j)x_jY_ij` (`Finset.sum_comm`, `hγ`).

Definitions (in this file):
```lean
/-- The summand `(i, j)` of (E.JW) after the cubic entries have cancelled; `b` belongs to the second axis `Y`. -/
noncomputable def pairTerm (β τ l X Y b f : ℝ) : ℝ :=
  5 * β / 12 * (X - Y) ^ 2 * (τ * f - X * Y * f ^ 2 / 2)
    + β / 12 * (X * Y) * (2 * b * f * (X - Y) * ((1 - l) * X - Y) / (X + 2 * Y) - 52.5 * β / 3.96 * Y * b ^ 2 * f ^ 2 * (X - Y) ^ 2 / (X + 2 * Y))
/-- The symmetric test value `f` for a pair of axes. -/
noncomputable def pairF (τ X Y : ℝ) : ℝ := (0.985 * τ / (X * Y) + 0.132 / (X + Y)) / 1.432
```

**J4** (90) → J3, [B2] D4(b) `weightedPair_one`, D6 `cubic_square_completion`, R2 `rowCost_one`, R3 `rowCost_one_sub`
```lean
theorem oddReserve_cubic_ge (hu) (hF) (hs) (hx : ∀ i, 0 < x i) (h7 : ∑ i, x i = 7) (T : TestCoeffs) {β τ : ℝ} (hβ : 0 ≤ β) (hp : ∀ i, T.p i = τ * (1 / x i - 1))
    {f : Fin 7 → Fin 7 → ℝ} (hf : ∀ i j, f j i = f i j) :
    firstHarmonicMass u * (0.308 * (3 - 2 * spreadGain x) ^ 2 / 3 * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
        + ∑ i, ∑ j, pairTerm β τ (spreadGain x) (x i) (x j) (T.a + T.p j) (f i j))
      ≤ 26.25 * β * oddReserve u e T + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x) + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1
```
 J3 with `γ i j = -(x i - x j) * f i j`, times `26.25β`; `x_ix_jγ_ij(p_i-p_j) = τ(x_i-x_j)²f_ij` (`p_i - p_j = τ(x_j-x_i)/(x_ix_j)`, `field_simp`). D6 with `F i j = 1 - φ i j`, `φ i j = 52.5*β/3.96 * x j * (T.a + T.p j) * f i j`, `l = spreadGain x`.
 Cubic terms, termwise by `ring`: `26.25β·2(x_i-x_j)f_ij(a+p_j)x_jY_ij + 3.96(x_i-x_j)(1-φ_ij)Y_ij = 3.96(x_i-x_j)Y_ij`; the sum is `3.96 * weightedPair u 1`. Then `rowCost_one_sub`, `rowCost_one`:
 `(.396/63)·49 = .308`; `26.25β/63 = 5β/12`; `(.396/63)·φ = (β/12) x_j b_j f`; `(.396/63)φ² = (β/12)(52.5β/3.96)x_j²b_j²f²`. State the termwise identity as a separate real lemma (15 lines, `ring` treating `(x_i+2x_j)⁻¹` as an atom).

**J5** (20, reals) `0 < X`, `0 < Y`, `b' = b + τ*(X-Y)/(X*Y)`: `b' * ((1-l)*X - Y)/(X+2*Y) - b * ((1-l)*Y - X)/(Y+2*X) = (X-Y) * (b*(3-2*l)*(X+Y)/((X+2*Y)*(Y+2*X)) + τ*((1-l)*X-Y)/(X*Y*(X+2*Y)))`. `subst`; `field_simp`; `ring`.

**J6** (90, reals) → J5
```lean
theorem pair_gain_of_le {β τ l b₁ X Y b b' : ℝ} (hY : 0 < Y) (hXY : Y ≤ X) (hβ : 0.425 ≤ β) (hτ : 0 ≤ τ) (hl0 : 0 ≤ l) (hl : l ≤ 0.211) (hb : 0.58 ≤ b) (hb1 : b ≤ b₁) (hb' : 0.58 ≤ b') (hb1' : b' ≤ b₁)
    (hd : b' = b + τ * (X - Y) / (X * Y)) (hB : 52.5 * β / 3.96 * b₁ ^ 2 ≤ 3.24) :
    2 / 98 * (X - Y) ^ 2 * (0.1 * (4 * X * Y / (X + Y) ^ 2) + 0.38 * (4 * τ / (X + Y)) + 1.45 * (4 * τ ^ 2 / (X * Y)))
      ≤ pairTerm β τ l X Y b' (pairF τ X Y) + pairTerm β τ l Y X b (pairF τ X Y) + 2 * (0.308 / 98 * (3 - 2 * l) ^ 2 / 3 * (X - Y) ^ 2 * (X * Y / ((X + 2 * Y) * (Y + 2 * X))))
```
 Set `P = XY`, `σ = X+Y`, `f = pairF τ X Y ≥ 0`, `r₁ = ((1-l)X-Y)/(X+2Y)`, `r₂ = σ/((X+2Y)(Y+2X))`, `r₃ = Y/(X+2Y)`, `r₄ = X/(Y+2X)`, `M = 52.5β/3.96`.
 1. (J5, `ring`) sum of the two `pairTerm`s `= (X-Y)² * Br`, `Br = (5β/6)(τf - Pf²/2) + (β/6)P f b(3-2l) r₂ + (β/6)τ f r₁ - (β/12)M P f²(r₃b'² + r₄b²)`.
 2. `r₁ ≥ -l/3` (`(1-l)X - Y + (l/3)(X+2Y) = (X-Y)(1-2l/3) ≥ 0`); `r₂ ≥ (4/9)/σ` (`9σ² - 4(X+2Y)(Y+2X) = (X-Y)²`); `r₃ + r₄ ≤ 2/3` (`2(X+2Y)(Y+2X) - 3(Y(Y+2X)+X(X+2Y)) = (X-Y)²`); `r₃, r₄ ≥ 0`.
 3. Products (each a `mul_le_mul_of_nonneg_left`): `(β/6)τf r₁ ≥ -(5β/6)τf·(.211/15)`, `1 - .211/15 = .98593 ≥ .985`; `(β/6)P f b(3-2l)r₂ ≥ (5β/6)(P f/σ)·(.58·2.578·4/45)`, `.13291 ≥ .132`; `M(r₃b'²+r₄b²) ≤ M b₁²·(2/3) ≤ 2.16`, so the last term is `≥ -(5β/6)P f²·.216`.
 4. So `Br ≥ (5β/6)[P f(.985τ/P + .132/σ) - .716P f²] = (5β/6)·.716·P f²` because `.985τ/P + .132/σ = 1.432f` (definition of `pairF`).
 5. `P f² = (.970225 τ²/P + .26004 τ/σ + .017424 P/σ²)/1.432²` (`field_simp; ring`). `H_*`-share `≥ (.616/294)·2.578²·(4/9)·P/σ²` (from 2, `(3-2l) ≥ 2.578`).
 6. With atoms `τ²/P, τ/σ, P/σ² ≥ 0` and `(5·.425/6)·.716/1.432² = .123661`: `.11998 ≥ .11837`, `.032157 ≥ .031020`, `.0083436 ≥ .0081633`. Then multiply by `(X-Y)² ≥ 0`.

**J7** (20) → J6. The same for all `0 < X`, `0 < Y` without `hXY` (`rcases le_total Y X`; in the second case J6 with the axes and `b, b'` exchanged; `pairF τ Y X = pairF τ X Y`, right side symmetric: `mul_comm, add_comm`).

**J8** (75, three statements; `f : ℝ → ℝ → ℝ` symmetric)
 (a) `∑ i, ∑ j, (x i - x j)^2 * f (x i) (x j) = 98 * (spread x * pairAverage x f)` for symmetric `f` (this is the step `K₂` inside [B2] R2: ask II.B.2 to export it as `sum_sum_eq_pairAverage`); hence `∑∑ (x i - x j)^2 * (4*x i*x j/(x i+x j)^2) = 98 * (spread x * pairRatio x)` (`spread x = 0`: all `x i = 1`, both sides 0; else `pairRatio` unfolds by `if_neg`).
 (b) `(hx : ∀ i, 0 < x i) (h7) (hc : ∀ i, 1 + x i ≤ c) : 98 * spread x / c ≤ ∑ i, ∑ j, (x i - x j)^2 / (x i + x j)`: `c > 0`; termwise `1/y ≥ 2/c - y/c²` (`(y-c)² ≥ 0`); `∑∑(x_i-x_j)² = 98d`, `∑∑(x_i-x_j)²(x_i+x_j) = 98d + 14∑x_i(x_i-1)² ≤ 98d·c`. The last identity: expand with `∑x_i = 7`, `∑x_i² = 7+7d`, `S₃ = ∑x_i³` (`14S₃ - 14∑x_i²`).
 (c) `(hx) (h7) : ∑ i, ∑ j, (x i - x j)^2 * (4*τ^2/(x i * x j)) = 56 * correctionMass τ x`: termwise `(x_i-x_j)²/(x_ix_j) = x_i/x_j + x_j/x_i - 2`; both sides are `56τ²(∑1/x_i - 7)`.

**J9** (70) → J4, J7, J8
```lean
theorem oddReserve_gain (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (h7 : ∑ i, x i = 7) {β τ b₁ c : ℝ} (hx : ∀ i, 0 < x i) (hd : spread x ≤ 0.1176) (hβ : 0.425 ≤ β) (hτ : 0 ≤ τ)
    (hb : ∀ i, 0.58 ≤ 0.60 + τ * (1 / x i - 1) ∧ 0.60 + τ * (1 / x i - 1) ≤ b₁) (hB : 52.5 * β / 3.96 * b₁ ^ 2 ≤ 3.24) (hc : ∀ i, 1 + x i ≤ c) :
    firstHarmonicMass u * (0.1 * (spread x * pairRatio x) + 1.52 * τ / c * spread x + 0.828 * correctionMass τ x)
      ≤ 26.25 * β * oddReserve u e (sevenTest τ x) + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x) + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1
```
 J4 with `T = sevenTest τ x`, `f i j = pairF τ (x i) (x j)`. `S i j := pairTerm … + 0.308/98*(3-2l)^2/3*(x_i-x_j)²h_ij`; by J8(a) the bracket of J4 is `∑∑ S i j`; `2∑∑S = ∑∑(S i j + S j i)` (`Finset.sum_comm`) `≥ (2/98)∑∑(x_i-x_j)²[…]` (J7). Then J8. `l = spreadGain x ∈ [0, .211]`: `div_le_iff₀`, `21d ≤ .211(9+23d)` for `d ≤ .1176` (value `.21099`).
 Use for I: `b₁ = .7575`, `c = 2.84`; for II: `b₁ = .708`, `c = 2.693` (`52.5β/3.96·b₁² = 3.2331, 3.1899`).

### 3.3 Group S, `SixSphere/LastScalar.lean` (real numbers)

**S1** (50) `correctionMass 0.030 x ≤ 0.00407` if `∀ i, 0.16 ≤ x i`, `∑ x = 7`, `spread x ≤ 0.1176`; `correctionMass 0.0475 x ≤ 0.0037` if `∀ i, 0.307 ≤ x i`, `∑ x = 7`, `spread x ≤ 0.08`.
 With `(b₀, y, κ) = (4/25, 57/50, 15625/3249)`, resp. `(307/1000, 28/25, 78125/30086)` (`κ b₀ y² = 1`), for `x > 0`: `(1-x)² + κ(x-b₀)(x-y)² = x(κ(1-b₀)(1-y)² + (1+κ(2-b₀-2y))(x-1) + κ(x-1)²)` (`ring`). So `x_i(τ(1/x_i-1))² = τ²(1-x_i)²/x_i ≤ τ²(a₀ + a₁(x_i-1) + κ(x_i-1)²)`.
 Sum: `≤ τ²(7a₀ + 7κ·spread x)`: `.0040619`, `.0036902`.

**S2** (50) values of the core: for `K = R.core x D` (any `R`): the list in Step 0, each as a conjunct: `K.G = .36 + R.β*(.756 - 7*R.τ)`, `K.L₀ = .36*R.β`, `K.JStar`, `K.Lc`, `K.W`, `K.DH`, `K.Dm`, `K.Af`, `K.F₀`, `K.F₁`, `K.H`, `K.T.Dp t = 13.5 - 4*t`, `K.T.K₁`, `K.T.KZ`, `K.T.ρ`, `K.T.Tf`. `simp only [LastRow.core, …]; norm_num [sevenTest, TestCoeffs.…]; ring`. Make two lemmas (test constants; core constants).

**S3** (40) → S2. `(hR) (h : R.Region D)`: `1.35*R.β ≤ K.H` and `K.H ≤ (if row I) 0.599, (row II) 0.674` (state as two conjunct lemmas). `ρ₁ ≤ .00971`: `t/(1-(8/27)t) ≤ .168` (`div_le_iff₀`; `t ≤ .16`), `1-(13/54)z ≥ .9614`. Then linear: `.59713`, `.67259`. `ρ₁ ≥ 0`. Consequence: `0 ≤ K.H - .10 - .13*(D.x 0 - 1)` (`x₀ ≤ 1.84`).

**S4** (45) → S2, S3. `(hR) (h : R.Region D) : 6 * R.δ + 0.285 ≤ K.meanCoeff - R.κ * D.t * D.R₀ - 6 - R.β * R.cE`.
 `506.25/(13.5-4t) ≥ 37.5 + (100/9)t` (`le_div_iff₀`: difference `(400/9)t²`); `z e/(13.5-4t) ≥ t e/13.5` (`z ≥ t`, `e ≥ 0`). With `D.R₀ = 1 + 6e`: atoms `t, te, w, H`. Constants: `-24H_up - 1.8 - 6G + 61.25L₀ + β(58.125 - 15.015625·1.1416) = 7.0607, 8.9002`, needed `6.67125, 6.82236`; `t`: `β·3.1·100/9 = 14.63 ≥ 11.8`, `16.53 ≥ 14`; `te`: `β·3378.515625/13.5 = 106.3 ≥ 70.8`, `120.1 ≥ 84`.

**S5** (50) → S2. `(hR) (h) : K.projectionCost ≤ R.δ * D.R₀`. `D₀ = 7.212134.. - 1.616113..v` (I), `7.429491.. - 1.737522..v` (II).
 I: `D₀ ≥ 5.59 ≥ DH`, so the first `max` is 0 and the second is `≤ 10.17 - 5.59 = 4.58`. II: `DH - D₀ ≤ .0882v` (`= -1.649331..(1-v) + .08819..v`), second `max ≤ 10.16 - 5.78016 = 4.37984`. `v(1-v) ≤ 1/4`, `Z₀ ≤ .16`, `s ≥ .9769`:
 I `.015·4.58·.16/4 = .002748 ≤ .00275`; II `.0882/(72·.9769) + .015·4.37984·.16/4 = .003882 ≤ .0042`. First prove the generic real lemma `R₀*(m₁/(18*s)*(1-v) + .015*m₂*Z*v*(1-v)) ≤ R₀*(a/(72*.9769) + .015*b*.16/4)` for `m₁ ≤ a*v`, `0 ≤ m₂ ≤ b`.

**S6** (45) → S2. `(hR) (h) : (K.W * √(0.0136 * spread D.x) + 2 * R.β * 1.55 * 31.25 * √(correctionMass R.τ D.x / (7 * D.s))) ^ 2 ≤ 4 * 6 * R.Vc`. `Real.sqrt_le_iff`: I: roots `≤ .04`, `≤ .0244`; II: `≤ .033`, `≤ .02327`. Squares `3.68950 ≤ 3.696`, `3.44861 ≤ 3.456`. `pow_le_pow_left₀`.

**S7** (35) `0 < μ ≤ 1`, `1/μ ≤ y`, `y ≤ 1.013`, `K`: `0.90 ≤ (28*K.G*μ + K.Lc*y)/(2*K.W) ∧ … ≤ 1`. `Lc/μ + 28Gμ - (28G + Lc) = (1-μ)(Lc/μ - 28G) ≥ 0`. I: `41.2805 ≥ 41.2296`, `41.602 ≤ 45.81`; II: `43.6718 ≥ 42.2721`, `44.035 ≤ 46.97`.

**S8** (45) → S2, S3. degree two. `(hR) (h) (hθ : θ₀ ≤ D.θ)` with `θ₀ = 0.30` (I), `0.42` (II): `0.86 + 14.6 * (0.098 * spread D.x + 0.036 + (0.146 + 0.056 * (D.x 0 - 2)) * D.θ) ≤ K.Q₂`.
 `K.Q₂ = c₀ - 10K.H - (5/3)L₀x₀ + c₁θ`, `(c₀, c₁) = (316059/44000, 28890553/4950000)` (I), `(52863/6875, 15439003/3093750)` (II) (`norm_num [nuDegree, Comparison.Wj]`, `ring`). Replace `x₀θ ≤ hi·θ` (`θ ≥ 0`), then linear; margins `.320`, `.267`, slope in `θ` `≥ 3.1`.

**S9** (80; three lemmas) → S2, S3. Generic (15): `0 ≤ q → M ≤ r*q → c ≤ 17/8*X*q → 0 ≤ L → 0 ≤ b → n ≤ a - r*b - 85/8*X*L → n*q ≤ a*q - b*M - 5*L*c` (`linarith [mul_le_mul_of_nonneg_left hM hb, …]`; `n*q ≤ (…)*q` by `mul_le_mul_of_nonneg_right`).
 For `K = R.core x D`, `ch := 0.86 + 21*K.G*lengthVariance D.x 1`, given `lengthVariance D.x 1 ≤ .0126*spread D.x`, `M ≤ 2j/(2j+7) q`, `cost ≤ 17/8 x₀ q`:
 (4) `(9.6 + ch) * D.q 4 ≤ K.tail cost 4`; (6) `(25.904 + ch) * D.q 6 ≤ K.tail cost 6`; (8+) for `j ≥ 8`: `(0.088 * sphericalEigenvalue 6 j + ch) * D.q j ≤ K.tail cost j`.
 `j = 4`: `λ = 36, ν = 40, r = 8/15`; `a = 12H + 9 + 8G + J + 38.75L₀`, `b = 14.94 + 8G + J + 36.5625L₀`. `j = 6`: `λ = 66, ν = 70, r = 12/19`; `a = 42H + 18 + 8G + J + (36.25+10/7)L₀`, `b = 23.04 + 8G + J + (36.25+12.5/70)L₀`. Use `H ≥ 1.35β`.
 `j ≥ 8`: use `r ≤ 1` and `12.5/ν ≤ 100/ν`, so `a - rb ≥ H(λ-24) + .03λ - 7.02`; needed `H(λ-24) + .03λ - 7.02 - (85/8)x₀L₀ - ch - .088λ ≥ 0`: at `λ = 104` `28.97, 34.80`, slope `H - .058 > 0`; `λ ≥ 104` from `8 ≤ j`.

**S10** (25) `theorem pairing_ge {A N q q' u v L : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (hu : 0 ≤ u) (hv : 0 ≤ v) (hN : N ^ 2 ≤ L * (q * q')) (h : A ^ 2 * L ≤ 4 * u * v) : -(u * q + v * q') ≤ A * N`. `(AN)² ≤ 4uv·qq' ≤ (uq+vq')²`; `(abs_le_of_sq_le_sq' _ _).1` ✔ (`Algebra/Order/Ring/Abs.lean`).
 and `theorem tsum_absorb {c : ℝ} {f g q u v : ℕ → ℝ} (h0 : u 0 * q 0 ≤ c) (hf : ∀ i, (u (i+1) + v i) * q (i+1) ≤ f i) (hg : ∀ i, -(u i * q i + v i * q (i+1)) ≤ g i) (hu : ∀ i, 0 ≤ u i * q i) (sf : Summable f) (sg : Summable g) : 0 ≤ c + ∑' i, f i + ∑' i, g i`:
 induction `u n * q n ≤ c + ∑ i ∈ range n, (f i + g i)` (`Finset.sum_range_succ`), then `ge_of_tendsto'` ✔ with `(sf.add sg).hasSum.tendsto_sum_nat.const_add c`, `Summable.tsum_add`.

**S11** (60) the collection. For each row, from row_total (hypothesis `h`, written with numerals exactly as in Step 1, atoms `z, d, A, Rr, T`, `hz : 0 < z`, `hz' : z ≤ .16`, `0 ≤ d`, `0 ≤ T ≤ Tm`) deduce `lastSum… ≤ 0`. Introduce atoms `d/z`, `A*d/z`, `Rr*d/z`, `T/z` (`div_add_div_same`, `mul_div_assoc`), `1/(1-.2407z) ≤ 1/(1-(13/54)z)` (`one_div_le_one_div_of_le`), `4β = 1.7, 1.92`. Remaining `linarith`; coefficients of (left side of row_total − lastSum):

| | constant (after `(c_T - 1.803)Tm`, `(c_T - 2.04)Tm`) | `z` | `d` | `d/z` | `T/z` |
|---|---|---|---|---|---|
| I | `.000776` | `.0000333` | `.00005` | `.000280` (+`1.52·.03/2.84 - .016`) | `.001` |
| II | `.001543` | `.00006` | `.00004` | `.00006` (+`1.52·.0475/2.693 - .0267`) | `0` |

 Use `1.52*0.03/2.84 ≥ .016`, `1.52*0.0475/2.693 ≥ .0267` (`norm_num`) before `linarith`.

**S12** (45) the diagonal, scalar part of M3. `0 < z`, `0 ≤ T ≤ Tm`, `0 ≤ d`, `0 ≤ e`, `0 ≤ q`, `0 ≤ W ≤ 1/18 + 4/3 e + 5/9 q`, `1 - x₆ ≤ 1 - lo`: for each row
 `β*(T*((113/18)/z + (203/18)*W + 161/36 + (1309/18)*e + (2240/81)*q) + (272/9)*τ^2*d/z) + 6*β*τ*(1-x₆)*W ≤ (a_T*T + a_d*d)/z + c₀ + c_T*T + .114*q + .285*e`.
 Products: `T*W ≤ T/18 + Tm*(4/3 e + 5/9 q)`, `T*e ≤ Tm*e`, `T*q ≤ Tm*q`, `(1-x₆)*W ≤ (1-lo)*W`. Values: `q: .0944, .11291 ≤ .114`; `e: .2375, .28227 ≤ .285`; constant `.00357, .0052668`; `T: 2.16698, 2.44741`; `T/z: 2.66806, 3.01334`; `d/z: .01156, .0327307`.

### 3.4 Group A, `SixSphere/LastAdmissible.lean`

**A1** (70) → S1. `rowI.Region D` from `h1, h13, h17, hF, hu, hharm`; `rowII.Region D` if also `spread x < .08`. `z < Z₀ < .16`: `h1.z_lt_of_Z₀_lt h17.Z₀_lt` ✔; `t = zs ≤ z`; `s ≤ 1` (`h1.s_add_B_le`, `h1.B_nonneg`); `s ≥ .9769` from `(1-s)/s < .0236`; `B < .0036s ≤ .0036` (`h13.mean_lt`);
 row II: `(x_i-1)² ≤ 6 spread x < .48 < .693²` ([C2] D1 `sub_one_sq_le_six_mul_spread`) gives `.307 ≤ x_i ≤ 1.693`. `0 ≤ v`: `q ≥ 0` (`harmonicComponentSq_nonneg`, `Finset.sum_nonneg`), `U ≥ 0` (`tsum_nonneg`), `R₀ ≥ 1`. `v ≤ 1`: second conjunct of `angular_energy_estimates` (left side `≥ 0`, `R₀ > 0`).

**A2** (35) → CU1d, CU2. `IsLinearBound u 6 58.25`: `c₀ = 3.8125`. `‖A b‖² = s‖V b‖² ≤ x₀ ≤ 1.84` (`normSq_normalizedHarmonic_le hF hs b` ✔, `SixSphere/EightColumns.lean`; `s ≤ 1`), `B ≤ .0036`, `degreeMass u 2 ≤ 1 - s ≤ .0231` ([B45] B1: `∑ n_j = 1`, `n_1 = s`, `sum_le_hasSum`): `8 - 3.68 - 8(.0144 + .0410667) = 3.8762`.

**A3** (45) → [II.3] F2. `theorem cross_bound (hF) (hs) {T : TestCoeffs} {P ε : ℝ} (hP : 0 < P) (hp : ∀ i, 0 ≤ T.p i + ε ∧ T.p i + ε ≤ P) (ξ y) : ⟪V ξ, y⟫ * ⟪corrMap u e T ξ, y⟫ - ⟪V ξ, corrMap u e T ξ⟫ * ‖y‖ ^ 2 ≤ (P/4 - ε) * ⟪V ξ, y⟫ ^ 2 + ε * (‖V ξ‖ ^ 2 * ‖y‖ ^ 2)`.
 `W = corrMap ξ + ε • V ξ`: `‖W‖² = ∑(p_i+ε)²x_iξ_i² ≤ P∑(p_i+ε)x_iξ_i² = P⟪V ξ, W⟫`; `⟪Vξ,y⟫⟪W,y⟫ ≤ (P/4)⟪Vξ,y⟫² + ⟪W,y⟫²/P` (`(P⟪Vξ,y⟫ - 2⟪W,y⟫)² ≥ 0`), `⟪W,y⟫² ≤ ‖W‖²‖y‖²`. Expand `⟪W,y⟫ = ⟪corrMap ξ,y⟫ + ε⟪Vξ,y⟫`.

**A4** (45) → A3. field `cross` for `R.core x D`: `10.5*.6*5 = 31.5`; I: `ε = .015`, `P = .1725` (`p_i ≤ .1575`, `p_i ≥ -.0137`): `31.5(P/4-ε) = .8860 ≤ .89`, `31.5·ε·1.84 = .8694 ≤ .87`; II: `ε = .02`, `P = .128` (`-.01945 ≤ p_i ≤ .10723`): `.378 ≤ .38`, `31.5·.02·1.693 = 1.06659 ≤ 1.067`; `‖V ξ‖² ≤ x₀ ≤ hi` on the sphere (`normSq_normalizedHarmonic_le` ✔).
 Bounds of `p_i = τ(1/x_i - 1)`: `one_div_le_one_div_of_le`. Export `p_bounds : -ε ≤ p_i ∧ p_i ≤ P - ε`; it also gives `hb` of J9 (`.58 ≤ .6 + p_i ≤ .7575`, `.708`).

**A5** (30) → S2, A4. field `quad`: `Amin = 13.92` (I), `16` (II), `ω = 1/10`, right disjunct. `Af + 24.5β·6·p_i ≥ Af - 147βε`: `13.924671.. ≥ 13.92`, `16.0153 ≥ 16`. `1.1(8.4β+Dm')²/Amin + 9.45β + Dm' = 10.16362 ≤ 10.17`, `10.15987 ≤ 10.16`. `11(28β)²(4T/21)/Amin = .086753 ≤ .0868`, `.087522 ≤ .0876` (`T ≤ Tm`).

**A6** (50) → S6, S7. field `variance`: `Vφ = 0.0136 * spread x`. `μ = lengthMean x`: `0 < μ` ([B45] D7b; or `φ² ≤ √x₀ φ`), `μ ≤ 1` ([II.3] M0). `angular_inverse_estimates` .1: `y = lengthWeight s x / √s`, `1/μ ≤ y ≤ √(1+2d/9) ≤ 1.013` (`1.013² = 1.026169 ≥ 1.026134`). `lengthVariance_le` third item with `r = K.rφ ∈ [.90, 1]`; S6.

**A7** (70) → S2–S7, A2, A4–A6. `theorem lastRow_admissible (hR) (…) : (R.core x (sixHarmonics u x)).Admissible u e`. Remaining fields: `C_moment`: `inverseMomentConstant_table` conjunct 5 (I), 6 (II) ✔ (statement in `LengthMoments.lean`); `paid`: `5.97 ≥ 0`, `5.87 ≥ 0` at `v = 1`; `reciprocal`: [II.3] S3b (equality; `T.τ = 8/27`, `T.δz = 13/54`; `1-(8/27)t > 0`, `1-(13/54)z > 0`);
 `diag`: `x_i·τ(1/x_i-1) = τ(1-x_i)`, `field_simp`; `mix`: `4.5(.6·14/9+.4) = 6 = 2·.6·5`, `norm_num`; `L₀_le`: `.9β ≤ 2.592β`; `Dm'_le`: `2.87 ≤ 3.1911`, `2.6 ≤ 3.6041`; `DH_le`; `Dp_ne`: `13.5 - 4t > 0`; `add_eq`, `r_ge`, signs: `norm_num [sevenTest]`.

### 3.5 Group M, `SixSphere/LastTests.lean`. Common hypotheses: `hu hharm hF hs ht`, `(hR : R = rowI ∨ R = rowII)`, `(h : R.Region (sixHarmonics u x))`; `K := R.core x D`, `cost j := contractionCost u j / t`.

**M1** (90) → S8, S9, S10, `degree_coupling`, [II.3] E6. `0 ≤ (K.Q₂ - 0.86) * D.q 2 - (0.86 + 21 * K.G * lengthVariance x 1) * D.U + (∑' i, K.tail cost (2*i+4)) + ∑' i, K.A (2*i+2) * D.N (2*i+2)`.
 `tsum_absorb` with `c = (K.Q₂ - .86) * D.q 2`, `f i = K.tail cost (2*i+4) - (.86 + 21*K.G*Var) * D.q (2*i+4)`, `g i = K.A (2*i+2) * D.N (2*i+2)`, `q i = D.q (2*i+2)`, `u, v : ℕ → ℝ` by pattern matching: `u 0 = 14.6*L₂, u 1 = .7, u (i+2) = .044*λ_{2i+6}`; `v 0 = 8.9, v 1 = 23, v (i+2) = .044*λ_{2i+6}`.
 `h0`: `q₂ = 0` trivial (`mul_zero`); else `θ ≥ 1 - 5√(d/6) ≥ .30, .42` (`√(d/6) ≤ .14`, resp. `≤ .116`), S8. `hf`: `i = 0, 1` S9 (4), (6); `i+2`: S9 (8+) at `j = 2i+8` and `λ_{j-2} ≤ λ_j`. `hg`: `i = 0`: S10 with `L = L₂` (third claim of `degree_coupling`), `A₂² ≤ 519.76`; `i = 1`: `L = (x₀/4)²`, `(A₄x₀/4)² ≤ 64.4`;
 `i+2`: `|A_j|x₀/8 ≤ .044λ_j` for even `j ≥ 6`: `A_j = .18(j²+7j-30) - S`, `S = 16G+52.5L₀+2J = 19.7085, 20.5728`; upper `.18(j²+7j-30) ≤ .19(j²+5j)`, lower `S - .18(j²+7j-30) ≤ .19λ_j` for `j ≥ 6`; `.19·1.84/8 = .0437`. Claim 1 of `degree_coupling` squared: `N² ≤ (x₀/4)²(q_jq_{j+2})` (`Real.sq_sqrt`, `sq_abs`). Summability: E6.

**M2** (45) → M1, S3–S5. (e) of Step 1. Unfold `Core.sum`; `D.rOdd ≥ 0` (`tsum_nonneg`, `λ_j ≥ 24` for `j ≥ 5`); S4 times `e ≥ 0`; S5; `Vc + βcE + CZ + .114 ≤ .86` times `q₂ + U ≥ 0`. `linarith`.

**M3** (45) → CU3c, S12, [II.3] E5. (d) of Step 1. CU3c for `sevenTest`: `∑(x_ip_i)² = 7τ²d`, `(5 + 11.25·(14/9)² - 2) = 272/9`; divide by `t` (`div_le_iff₀`); units `B = t e`, `n₂ = t q₂`, `(1-s)/t = w/z`, `1/t = (1+w)/z`, `s/t = 1/z`. `W = w/z ≤ 1/18 + 4/3 e + 5/9 q₂`: E5 with `rOdd ≥ 0`, `∑'(λ-24)q ≥ 0`.

**M4** (90) → J9, M2, M3, A7, `core_comparison`, `third_harmonic_core`. `theorem lastRow_total (hR) (h) (htr : 0 ≤ testTrace u e x (sevenTest R.τ x)) : (row_total) ≤ 0`, stated with `R.β, R.τ, R.δ` and the four diagonal constants as numerals per row (two conjunct implications `R = rowI → …`, `R = rowII → …`).
 J9 divided by `t`: `s·X/t = X/z`, `s d/t = m`, `degreeMass u 3/t = D.q 3`, `weightedMass u 3/t = D.M 3` (`simp [sixHarmonics]`). In `core_comparison` replace `5.25*(6-1) = 26.25`, `5*1.4 = 7`, `2*.6*5 = 6`, `P.η = R.τ`. `stressSum D` is the first part of `third_harmonic_core` up to `ring`. `β tr/t ≥ 0`. `linarith` with atoms `odd/t, diag/t, WP₁/t, stressSum D, K.sum`.

**Target** (40): `by_cases`/`constructor`; I: A1, `h20 0.030 (Or.inl rfl)`, M4, S11; II: `h20 0.0475 (Or.inr ⟨rfl, hd⟩)`. `rowI.τ = 0.030` by `rfl`; `hs`, `ht` from `h1.s_gt`, `h1.t_pos`. Add the new imports to `LastTests.lean` and the files to `HarmonicMap.lean`.

## 4. What is needed from other plans
* [II.3]: `Defs/ComparisonCore.lean`; `core_comparison`; F1, F2 (coordinates, Bessel); the inner step `YV_i = s x_i²/7 + ρ_i`, `ρ_i ≤ x_i(1-s)` of F7; E5; E6 (summability of `tail`, `A·N`, `D.q`); M0; S3b.
* [B2]: E1 `third_harmonic_core`, D4(b) `weightedPair_one`, D6 `cubic_square_completion`, D8 `integral_cubic_link`, R2 `rowCost_one` (with its step J8(a) exported), R3 `rowCost_one_sub`, `cubicEntry`, `rowCost`.
* [B1]: the target `degree_coupling`, Q0. [B3]: conjunct 8 of `exterior_product_estimates` (`17/8`). [B45]: `angular_energy_estimates` .2, `angular_inverse_estimates` .1, B1, A4, D7b (`μ > 0`). [C2]: D1, `lengthVariance_le` items 3 and 4. II.C.1: rows 5, 6 of `inverseMomentConstant_table`.
* If `Core`/`CoreParams` change during the proof of II.3, only S2, A7, M2, M4 of this plan are affected.

## 5. Numerical checks (`p2/py/II.D/`, run with `sh run.sh <file>`)
* `rows.py`, `nums.py` (fractions): all constants of Step 0, `Amin, DF, CZ, D₀, r_φ`, `Q₂` coefficients, degrees 4 and 6, S1 identities.
* `region.py` (float, 60,000 points per row, 60% at the corners of `0 < z ≤ .16, 0 ≤ w ≤ .0236, 0 ≤ e, Z₀ ≤ .16, ze ≤ .0036, d ≤ dm, 1 ≤ x₀ ≤ hi, v ∈ [0,1], θ ≥ 1-5√(d/6)`): S4 margins `.866, 2.59` (with exact H), S5 `.00047, .0020`, `r_o` coefficient `≥ .367`.
* `even.py` (float, 100,000 points; it uses `v = 9.0` at degree two, the final `8.9`, `14.6` are in `nums.py`): table of Step 4 without (E.ZD), `N_j`-margin `≥ .358` for all even `6 ≤ j < 400`, coefficient margin `≥ 44` for `8 ≤ j < 400`.
* `scalars.py` (fractions): S1, S3–S7, S11, S12 with the margins quoted above.
* `pair.py`: J5 and step 1 of J6 as exact identities (300 random rational cases, arbitrary `f, l, b`); J6 on 200,000 points per row over the full range of `X, Y`, `l ∈ [0,.211]`: `(gain - target)/((X-Y)²R/49) ≥ .0088` (I), `.0167` (II), worst at `X ≈ Y ≈ hi`, `l = .211`; J8 exact (200 cases).
* `jw.py` (fractions, polynomial maps `S⁶ → R⁸` with random odd and even parts): D8, J3 with `γ = -(x_i-x_j)f`, `J3 ≤ ∑c_ij² ≤ odd`, cancellation of all cubic entries: exact.
* `j4.py` (fractions): J4 as typed is an exact identity when J3 and D6 hold with equality (60 random cases, arbitrary `β, τ, f, Y_ij`).
* `jwfull.py` (fractions): J9 on 8 random maps `√s Vξ +` cubic, `x` in range: true. `jwmin.py` (float): J9 minimized exactly over the 42 coefficients of `Π₃(ξ_aξ_j²)` in direction `a`, 24 spectra per row: right/left `≥ 1.507` (I), `1.604` (II).
* `cu.py` (float): CU1d and CU3c on the genuine harmonic maps M1–M3 of II.3 (`E = 6.249, 6.250, 7.225`): true; the sharp form with the square root is also true; `diagSquare = .000034 ≤ .000046` on M2 (the only one with a nonzero admissible `p`).
* `final.py` (float, 150,000 points per row): row_total − lastSum `≥ .00099, .00154`; the full chain (core coefficients, exact `H`, CU3, J9) − lastSum `≥ .0019, .0036`.

**Constants of the paper (lines 3728–4177): all correct.** Notes: (i) `.513` in line 3887 is needed only in II; in I `52.5βaεX = .3695`; (ii) with the core's `4/21` and `ω = 1/10` the projection bound in I is `.00275` instead of `.0027` (constant sum `1.8102 < 1.811`); (iii) `d ≤ .1176` gives `A_* = .21099 < .211`, margin `10⁻⁵`.
**II.3.md §7.2:** its parameters are correct (`Amin/β = 32.759, 33.376`; `DF = 10.168, 10.147`; `CZ = .0868, .0874`); this plan uses instead `σ = 6`, `Dm' = 2.87, 2.6` (plain decimals), `cE = .87, 1.067` (as numbers; `β cE = .36975, .51216`), and no `√(eq)`.

## 6. Risks
1. Tight numbers, do not round: `δ_I = .00275` (needs `.002748`), `D₀ ≥ 5.59` (`5.59602`), `Amin = 13.92` (`13.92467`), `DF` (`10.16362 / 10.17`, `10.15987 / 10.16`), `cE_II` (`1.06659 / 1.067`), `r_φ ≥ .90` in I (`.90111`), `T/z` coefficient in II (0), `A_* ≤ .211`.
2. `TestCoeffs.τ` (`8/27`), `LastRow.τ`, `CoreParams.η`: three different things; `η = LastRow.τ`.
3. `cE, cD` enter `Core` multiplied by `β`; the paper's `c_D = .38, .19` are `β·cD`.
4. `D.q 1 = D.M 1 = D.N 1 = 0`: use `weightedPair u 1` in J4, J9, M4.
5. J3: the summation over `Fin 7 × Fin 7` must stay symbolic (`Finset.sum_comm`, never `Fin.sum_univ_seven` on integrals). In J6 keep `r₁…r₄, f` as variables; `nlinarith` only for the three polynomial facts of step 2.
6. `norm_num` on `rowI` fields: unfold with `simp only [rowI, rowII]` first. S2 is the only place where `TestCoeffs.*` and `Core.*` are unfolded.
7. For FILL.md (departures from the paper): explicit `f` in (E.JW); parameter `l = A_*` instead of the inversion; no (E.ZD); `(√B+√(4n₂/3))²` linearized; `C_Z(q₂+U)` instead of (E.D5).

## 9. Status (added by the orchestrator)
Group A is DONE in `lib/P2/LastAdmissible.lean`; group M and the target are DONE in `lib/P2/LastTests.lean`.
Only group J is open: `oddReserve_gain` (J9), with the exact statement of `lib/P2/Stub_LastInputs.lean`. Do not write group A or M again.
