# Plan II.4 — `reducedBounds_of_comparison`, and the shared file `CoreUses.lean`

Paper: main.tex 1677–1917 (II.4), 1508–1519 ((E.AX)), 2007–2075 and 3728–3830 (diagonal square), 1782–1800 ((E.26)). No Lean was run for this plan.
✔ = the name was found by grep in the repository. `[B1]` = plans/II.B.1.md, `[B45]` = plans/II.B.45.md, `[II.3]`, `[II.5]`, `[II.D]` likewise.

## 0. Target and verdict

```lean
theorem reducedBounds_of_comparison {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h12 : ∀ P : ComparisonParams, (Comparison.mk firstTest P (sixHarmonics u x)).Admissible →
      IsLinearBound u firstTest.r P.Df → (Comparison.mk firstTest P (sixHarmonics u x)).sum ≤ 0) :
    (sixScalars u x).ReducedBounds
```

**TRUE exactly as stated.** No hypothesis is missing. Of `hu` only `hu.toIsSmoothLink` and `hu.harmonic` are used, and `hk` is not used:
rename it `_hk` (the glue in `Statement.lean` line 323 passes it by position), or put `set_option linter.unusedVariables false in` in front.

**Departures from the paper (all make the proof shorter):**

1. **(E.AX) and (E.A6) are NOT needed for II.4.** Take `D_f = 85.75 = 12.25·7`. Then `IsLinearBound u 7 85.75` is trivial, because the subtracted integral `5∫|∇u|²f²` is `≥ 0`. The larger `D_F` costs almost nothing.
2. `u₀ = 1/10`, `κ = 24β`, `D_-' = 5β` in all three rows, `β = 3/10, 3/10, 2/5`. Rows A and B differ ONLY in the constant `C`, so there are two sets of estimates, not three.
3. `V_φ = .018 d` in all rows: only the first item of `lengthVariance_le` is used.
4. `V_c` is included at every even degree in all rows; the even cost is `0` in row C.

| row | `β` | `u₀` | `σ` | `κ` | `C` | `D_-'` | `D_f` | `V_φ` | known | proves |
|---|---|---|---|---|---|---|---|---|---|---|
| A | 3/10 | 1/10 | 3 | 24β | .17 | 5β | 85.75 | .018 d | (E.1) | `d < .40`, `z < .72` |
| B | 3/10 | 1/10 | 3 | 24β | .10 | 5β | 85.75 | .018 d | A | `d < .20`, `z < .54` |
| C | 2/5 | 1/10 | 2 | 24β | .09 | 5β | 85.75 | .018 d | B | `z < .32`, `z e < .0036` |

**Consumes:** `degree_coupling` (II.B.1), `inverseMomentConstant_table` items 1–3 (II.C.1), `lengthVariance_le` item 1 (II.C.2), `angular_inverse_estimates` item 1 (the bounds for `a_*`; this edge is missing in PART2_PLAN),
[B45] B1 and B4 (`SixSphere/DegreeSums.lean`), `energy_splitting` ✔ (`SixSphere/InitialBounds.lean`). It does **not** consume II.3 or `CoreUses.lean`.

## 1. Notation

`D = sixHarmonics u x`, `K = Comparison.mk firstTest P D`; `D.toSixScalars = sixScalars u x`, `D.s = firstHarmonicMass u`, `D.x = x`, `D.t = linkEnergy u - 6` by `rfl`.
`z = D.z = t/s`, `w = D.w = (1-s)/s`, `e = D.eStar = B/t`, `d = spread x`, `X = x 0`, `θ = D.θ`, `v = D.vStar`, `q_j = D.q j`, `U = D.U = ∑' i, q_{2i+4}`, `N_j = D.N j`, `A_* = spreadGain x = 21d/(9+23d)`, `m = d/z`.
`R₀ = 1+6e`, `Z₀ = zR₀`, `1/s = 1+w`, `t = zs ≤ z`, `z e = B/s`, `λ_j = sphericalEigenvalue 6 j = j(j+5)`. `T` of the paper is `Tf`, `J_*` is `JStar`, `V_c` is `Vc`, `𝒟` is `projectionCost`, `ℳ` is `meanCoeff`, `D_-` is `Dm`.
Junk values: `s, t, z > 0` under (E.1), so no quotient of §1 is `0/0`. `θ = 0` if `q_2 = 0`; the argument uses only `θ ≥ 0` and (E.27), valid always. Non-summable `tsum`s would be `0`: summability is proved (P3, P4) before any splitting.

## 2. The mathematical argument

**Facts** (L1, C6): `z>0`, `0 ≤ e < .13`, `z(1+6e) < 1.6`, `0 ≤ w < .318`, `w ≤ z/8+1.75ze ≤ .3525z`, `0 ≤ d < 1.35`, `0 ≤ X < 2.6`, `X < .2943(6(1+w)+z)`, `t < 4/3`, `0 ≤ v ≤ 1`, `8(q_2+U) ≤ R₀`, `q_j ≥ 0`.

**Step 1 (constants).** With the choices above, exactly
`G = .36+1.06125β`, `L₀ = .3β`, `J = 6.21β`, `L_c = 58.125β`, `W = 11.16+32.73β`, `D_H = 14.085β`, `D_- = 9.15β`, `A_f = 12.53125β`, `D_F = (89703/3208)β`, `D₀ = G/C - (72075/16384)βv`,
`H = β(361/16 + (6/25)z + (36/25)(w+z/18) + (849/800)d + (59405/9801)z)/18 + d/50`,
`F₀ = 339769/245025 + (89730137/48514950)z - (27/440)/z`, `F₁ = 2.32125+1.06125z/18`,
`Q₂ = 24/25 + (7861/440)β - Xβ/2 - 10H + (486/125 - (187433/198000)β)θ`,
`Q_4 = 12H + 1.032 + (56/15-.4d)G + (7/15)J + L₀(19.25-85X/8)`, `Q_6 = 42H + 1638/475 + (56/19-.4d)G + (7/19)J + L₀(1115/76-85X/8)`,
`Q_j ≥ H(λ_j-24) + .03λ_j - 7.02 - .4Gd - (85/8)XL₀` (`j ≥ 4`), `A_j = .18j²+1.26j-11.16-45.15β`.

**Step 2 (mean).** For every `β > 0`: `ℳ - κtR₀ ≥ 43.17β - 3.96 - (4/3)Gd`.
`D_p = 55/4-5t`. Since `w ≤ (4/11)z`: `D_p(1+(4/11)z) = 55/4 + 5wt - (20/11)zt ≤ 55/4` (use `z - t = wt`), so `1/D_p ≥ (4/55)(1+(4/11)z)`; also `1/D_p ≥ 4/55`; `t ≤ z`. The coefficient of `β` is then at least
`43.17558 + 48.86983z - 8.50816z - 24z - 107.029375w + (334.4389-144)ze`, and `w ≤ z/8+1.75ze` leaves `43.17558 + 2.983z + 3.137ze`.

**Step 3 (projections).** `𝒟 ≤ R₀(a/(18s) + .006675·p·z)` if `(D_H-D₀)(1-v) ≤ a` and `D_F - max(D₀,D_H) ≤ p` (`v(1-v) ≤ 1/4`, `R₀ ≤ 1.78`, `.015·1.78/4 = .006675`).
A: `(.2350589+1.3197327v)(1-v) ≤ .46`, `p = 4.1632`: `𝒟 ≤ R₀(.0337+.0278z)`. B: `a = 0`, `p = 2.9247`: `𝒟 ≤ .0196zR₀`. C: `a = 0`, `p = 4.228`: `𝒟 ≤ .0283zR₀`.

**Step 4 (even degrees).** `V_c = W²·.018d/(4σ) ≤ .6602d` (A, B), `≤ 1.3234d` (C). Put `L₂ = .098d+.036+(.146+.056(X-2))θ ≥ 0`. By telescoping absorption (P2) with the weights (index `i` is degree `2i+2`)

| pair | weight on the lower degree | weight on the upper degree | needed | A, B | C |
|---|---|---|---|---|---|
| (2,4) | `19.5 L₂` | `κ₄ = 5.908 / 8.654` | `A_2² ≤ 4·19.5·κ₄` | `460.747 ≤ 460.824` | `674.961 ≤ 675.012` |
| (4,6) | `1.55` | `p₆ = 19.5 / 25` | `(XA_4/8)² ≤ 1.55p₆` | `29.76 ≤ 30.22` | `36.53 ≤ 38.75` |
| (6,8) | `1` | `ρ₆ = 12.02 / 18.56` | `(XA_6/8)² ≤ ρ₆` | `12.0140` | `18.5531` |
| (j,j+2), `j ≥ 8` | `.07λ_j` | `.07λ_j` | `X abs(A_j)/8 ≤ .07λ_j` | from `abs(A_j) ≤ .2λ_j` | same |

the sum over degrees `≥ 4` minus `V_cU` is `≥ -19.5L₂q_2`. Then (the coefficient of `θ` is `≥ .10 / .36`, drop it)
A, B: `Q₂-V_c-19.5L₂ ≥ 1.4673-1.1482z-2.9481d`; C: `≥ 1.9364-1.5309z-3.6703d ≥ .37 > 0`. For A, B put `E = max(0, 1.1482z+2.9481d-1.4673)/8`; the even part is `≥ -R₀E` as `q_2 ≤ R₀/8`.

**Step 5 (reduced inequality).** `H-.10-.13(X-1) ≥ 0`, `r_o ≥ 0`. The total coefficient of `e` is `≥ 5.991-.9045d-6P-6E ≥ 1.03` (A, B) and `≥ 11` (C). With `P` from Step 3 (without `R₀`):
* (AB) `z·K.sum ≥ .55486z² - .2440z - .01841 + .155625d + .308A_*d - .0376875dz - zP - zE`
* (C) `z·K.sum ≥ .73981z² - .10534z - .02455 - .0765d + .308A_*d - .04359dz - .0283z² + 11ze`

**Step 6 (scalar conclusion).** `K.sum ≤ 0` contradicts S1–S4 in rows A, B; S5, S6 give row C. Finally `B/s = ze < .0036`; `w ≤ z/8+1.75ze < .04+.0063 = .0463`; `X < .2943(6·1.0463+.32) = 1.9418 < 1.95`.
Between the rows: `z < .72 ⟹ w ≤ .2538 ⟹ s ≥ 1/1.2538 = .79758 ≥ .797`; `z < .54 ⟹ w ≤ .19035 ⟹ s ≥ .840089 ≥ .84`, `X ≤ .2943·7.6821 = 2.2609 ≤ 2.27`.

## 3. Lemmas for the target

Files (each: `module`, `public import …`, `@[expose] public section`, `namespace HarmonicMap`):

| file | lemmas | lines | needs |
|---|---|---|---|
| `Defs/Reduction.lean` | 1 structure, 2 definitions | 65 | `Defs/SixSphereComparison` |
| `Analysis/EvenAbsorption.lean` | P1–P4 | 110 | `Defs/Harmonics` |
| `SixSphere/CoupledScalars.lean` | L1 | 90 | `degree_coupling`, [B45] B1, B4, `energy_splitting` |
| `SixSphere/ReductionCoeffs.lean` | C1–C8 | 350 | `Defs/Reduction` |
| `SixSphere/ReductionScalar.lean` | S0–S7 | 200 | Mathlib, `Defs/SixSphere` |
| `SixSphere/ReductionRows.lean` | R1–R5 | 370 | P, C |
| `SixSphere/FirstReduction.lean` | T1–T6, target | 280 | all, II.B.5, II.C |

**Independent from the start (four provers):** P, C, S, and `CoreUses` (§4). L1 waits for II.B.1 and [B45] B1/B4 (state it with `sorry` first); R after P and C; T last. Total about 1,450 lines, 33 lemmas (+ §4).

### Definitions (`Defs/Reduction.lean`)

```lean
/-- The elementary relations between the scalars of a link `S⁶ → S^k` with `s > 0`, `t > 0`. -/
structure SixHarmonics.Coupled (D : SixHarmonics) : Prop where
  s_pos : 0 < D.s
  t_pos : 0 < D.t
  B_nonneg : 0 ≤ D.B
  X_nonneg : 0 ≤ D.x 0
  q_nonneg : ∀ j, 0 ≤ D.q j
  summable : Summable fun j => sphericalEigenvalue 6 j * D.q j
  v_nonneg : 0 ≤ D.vStar
  v_le : D.vStar ≤ 1
  w_le : D.w ≤ D.z / 8 + 1.75 * (D.z * D.eStar)
  N_le : ∀ j, 2 ≤ j → |D.N j| ≤ D.x 0 / 4 * √(D.q j * D.q (j + 2))
  N_two : D.N 2 ^ 2 ≤ D.q 2 * D.q 4 * (0.098 * spread D.x + 0.036 + (0.146 + 0.056 * (D.x 0 - 2)) * D.θ)
  θ_nonneg : 0 ≤ D.θ

noncomputable def reductionParams (β σ C d : ℝ) : ComparisonParams where
  β := β
  u₀ := 1 / 10
  σ := σ
  κ := 24 * β
  C := C
  Dm' := 5 * β
  Df := 85.75
  Vφ := 0.018 * d

noncomputable def reductionTest (β σ C : ℝ) (D : SixHarmonics) : Comparison :=
  ⟨firstTest, reductionParams β σ C (spread D.x), D⟩
```
(one docstring per field and definition). `D.w, D.z, D.eStar, D.R₀, D.Z₀, D.m` resolve through `toSixScalars`, as in `Defs/SixSphereComparison.lean`.

### P. `Analysis/EvenAbsorption.lean` (pure real analysis; shared with II.5 and II.D; P1, P2 are the statements of [II.D] S10)

**P1** (12)
```lean
theorem pairing_ge {A N q q' u v L : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hN : N ^ 2 ≤ L * (q * q')) (h : A ^ 2 * L ≤ 4 * u * v) : -(u * q + v * q') ≤ A * N
```
`(A*N)^2 = A^2*N^2 ≤ A^2*(L*(q*q')) ≤ 4*u*v*(q*q') ≤ (u*q+v*q')^2` (`mul_le_mul_of_nonneg_left hN (sq_nonneg A)`, `mul_le_mul_of_nonneg_right h (mul_nonneg hq hq')`, `sq_nonneg (u*q - v*q')`; `linarith`). Then `(abs_le_of_sq_le_sq' _ (by positivity)).1` ✔ (Mathlib, `Algebra/Order/Ring/Abs.lean`).

**P2** (28)
```lean
theorem tsum_absorb {c : ℝ} {f g q u v : ℕ → ℝ} (h0 : u 0 * q 0 ≤ c)
    (hf : ∀ i, (u (i + 1) + v i) * q (i + 1) ≤ f i) (hg : ∀ i, -(u i * q i + v i * q (i + 1)) ≤ g i)
    (hu : ∀ i, 0 ≤ u i * q i) (sf : Summable f) (sg : Summable g) : 0 ≤ c + ∑' i, f i + ∑' i, g i
```
Claim `u n * q n ≤ c + ∑ i ∈ Finset.range n, (f i + g i)`, induction: `n = 0` is `h0`; step: `Finset.sum_range_succ`, `linarith [hf n, hg n]` (the terms are linear after `add_mul`). So all partial sums plus `c` are `≥ 0`. `((sf.add sg).hasSum.tendsto_sum_nat).const_add c`, `ge_of_tendsto'`, `sf.tsum_add sg`.
No summability of the weights is needed, because the partial sums telescope.

**P3** (25) `theorem summable_even_mul {q c : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable fun j => sphericalEigenvalue 6 j * q j) {M : ℝ} {n : ℕ} (hc : ∀ i : ℕ, |c (2 * i + n)| ≤ M * sphericalEigenvalue 6 (2 * i + n)) : Summable fun i : ℕ => c (2 * i + n) * q (2 * i + n)`.
`Summable.of_norm_bounded` with `g i = M * (λ_{2i+n} * q (2i+n))`; summable: `(hs.comp_injective (i := fun i => 2*i+n) (fun a b h => by simpa using h)).mul_left M`; `norm_mul, Real.norm_eq_abs, abs_of_nonneg (hq _)`, `mul_le_mul_of_nonneg_right`.

**P4** (35)
```lean
theorem summable_even_pair {q N A : ℕ → ℝ} {X M : ℝ} (hX : 0 ≤ X) (hq : ∀ j, 0 ≤ q j) (hs : Summable fun j => sphericalEigenvalue 6 j * q j)
    (hN : ∀ j, 2 ≤ j → |N j| ≤ X / 4 * √(q j * q (j + 2))) (hA : ∀ j, 2 ≤ j → |A j| ≤ M * sphericalEigenvalue 6 j) (hM : 0 ≤ M) :
    Summable fun i : ℕ => A (2 * i + 2) * N (2 * i + 2)
```
`√(ab) ≤ (a+b)/2` (`Real.sqrt_le_iff`, `sq_nonneg (a-b)`), so `|A_jN_j| ≤ M(X/8)(λ_jq_j + λ_{j+2}q_{j+2})` (`λ_j ≤ λ_{j+2}`: `simp [sphericalEigenvalue]; push_cast; nlinarith`). `Summable.of_norm_bounded` with the sum of two series from `hs.comp_injective` (`i ↦ 2i+2`, `i ↦ 2i+4`).

### L. `SixSphere/CoupledScalars.lean`

**L1** (80)
```lean
theorem coupled_sixHarmonics (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hx : 0 ≤ x 0) :
    (sixHarmonics u x).Coupled
```
* `N_le, N_two, θ_nonneg`: `degree_coupling hu hF hs ht` items 1, 3, 4. `B_nonneg`: `sq_nonneg`.
* `q_nonneg`: `q j = if j = 1 then 0 else degreeMass u j / t`; [B45] B1 last item (`0 ≤ degreeMass u j`; or `Finset.sum_nonneg`, `harmonicComponentSq_nonneg` ✔), `div_nonneg`.
* `summable`: [B45] B1 second item gives `Summable (λ_j * degreeMass u j)`; `Summable.of_nonneg_of_le` against `(…).div_const t`; at `j = 1` the term is `0`.
* `v_nonneg, v_le`: [B45] B4: `t*(R₀*v) = 8n₂+30(P-B-n₂) ≥ 0` and `18n₃+44(Y-n₃) ≤ t*(R₀*(1-v))`, `n₃ ≤ Y`, `0 ≤ n₃`, `0 < R₀`; use `pos_of_mul_pos…`/`le_of_mul_le_mul_left` with `0 < t*R₀`.
* `w_le`: `energy_splitting hu` ✔ .2.1: `8(1-B-s) ≤ E-6(1-B)`, i.e. `8(1-s) ≤ t+14B`. `w = (1-s)/s` and `z/8+1.75(z*e) = (t/8+1.75B)/s` (`field_simp`, `t ≠ 0`); `div_le_div_of_nonneg_right`.

### C. `SixSphere/ReductionCoeffs.lean` (`K := reductionTest β σ C D`; C1–C5 are `norm_num`/`ring`; C6–C8 independent of each other)

**C1** (20) `theorem firstTest_coeffs : firstTest.Dc = 55/4 ∧ firstTest.Pc = 175/4 ∧ firstTest.Yc = 75/2 ∧ firstTest.C₁ = 109/8 ∧ firstTest.b₂ = 9/16 ∧ firstTest.A' = 3/10 ∧ firstTest.h₀ = 69/200 ∧ firstTest.T₀ = 849/800 ∧ firstTest.L = 361/16 ∧ firstTest.τ = 4/11 ∧ firstTest.δz = 61/198
 ∧ firstTest.α = 11881/2420 ∧ firstTest.Ds = 27/440 ∧ firstTest.Tf = 1631/16 ∧ firstTest.K₁ = 35/4 ∧ ∀ t, firstTest.Dp t = 55/4 - 5*t`. `refine ⟨…⟩ <;> norm_num [firstTest, TestCoeffs.…]`. Split into two theorems if slow. Later proofs rewrite with these values and never unfold `TestCoeffs` again.

**C2** (45) `theorem reductionTest_constants (hβ : 0 < β) : K.G = 0.36+1.06125*β ∧ K.L₀ = 0.3*β ∧ K.JStar = 6.21*β ∧ K.Lc = 58.125*β ∧ K.W = 11.16+32.73*β ∧ K.DH = 14.085*β ∧ K.Dm = 9.15*β ∧ K.Af = 12.53125*β ∧ K.DF = 89703/3208*β ∧ K.D₀ = (0.36+1.06125*β)/C - 72075/16384*(β*D.vStar) ∧ K.Vc = (11.16+32.73*β)^2*(0.018*spread D.x)/(4*σ)`.
`simp only [Comparison.G, reductionTest, reductionParams, firstTest_coeffs …]; ring`; `firstTest.a = 0.5` etc. are `rfl`. `DF`, `D₀`: `field_simp` then `ring` (`β ≠ 0`; `D₀` : `(58.125β)²v/(32·24β)`; do not clear `C`).

**C3** (35) `theorem reductionTest_H : K.H = β*(361/16 + 6/25*D.z + 36/25*(D.w+D.z/18) + 849/800*spread D.x + 59405/9801*D.z)/18 + spread D.x/50`;
`theorem reductionTest_F₀ : K.F₀ = 339769/245025 + 89730137/48514950*D.z - 27/440/D.z`; `theorem reductionTest_F₁ : K.F₁ = 2.32125 + 1.06125*D.z/18`. (`α/(1-1/10)² = 59405/9801`.)

**C4** (40) `reductionTest_Q₂`, `reductionTest_A : K.A j = 0.18*j^2 + 1.26*j - 11.16 - 45.15*β` (§2 Step 1; unfold `cDegree`), and for EVERY `K : Comparison`
```lean
theorem Q_four (K : Comparison) : K.Q 4 = 12*K.H + 1.032 + (56/15 - 0.4*spread K.D.x)*K.G + 7/15*K.JStar + K.L₀*(19.25 - 85/8*K.D.x 0)
theorem Q_six (K : Comparison) : K.Q 6 = 42*K.H + 1638/475 + (56/19 - 0.4*spread K.D.x)*K.G + 7/19*K.JStar + K.L₀*(1115/76 - 85/8*K.D.x 0)
```
`simp only [Comparison.Q, Comparison.Wj, sphericalEigenvalue, nuDegree]; push_cast; ring` (if `ring` stalls: `norm_num; ring`). `Q₂`: also unfold `Comparison.Q₂`, rewrite with C2 but keep `K.H` (`generalize K.H = H`).

**C5** (45) `theorem Q_ge (K : Comparison) (hG : 0 ≤ K.G) (hJ : 0 ≤ K.JStar) (hL : 0 ≤ K.L₀) (j : ℕ) : K.H*(sphericalEigenvalue 6 j - 24) + 0.03*sphericalEigenvalue 6 j - 7.02 - 0.4*K.G*spread K.D.x - 85/8*K.D.x 0*K.L₀ ≤ K.Q j`
 and `theorem Q_le (same) (hH : 0 ≤ K.H) (hd : 0 ≤ spread K.D.x) (hX : 0 ≤ K.D.x 0) {j : ℕ} (hj : 1 ≤ j) : K.Q j ≤ (K.H + 0.3 + 8*K.G + K.JStar + 137*K.L₀)*sphericalEigenvalue 6 j`.
Put `ρ = 2j/(2j+7) ∈ [0,1]`, `B = .4λ+2.1-.13(λ-24)+8G+J+L₀Wj = .27λ+5.22+8G+J+L₀(36.25+12.5/ν) ≥ 0`: `0 ≤ ρB ≤ B`; `0 ≤ 12.5/ν ≤ 100/ν ≤ 100` (`ν ≥ 1`). First: `linarith`. Second: drop `-ρB`, `-.4Gd`, `-85XL₀/8`, then `1 ≤ λ`.

**C6** (45) derived facts: `theorem reduction_facts (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) : 0 < D.z ∧ D.z < 1.6 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.13 ∧ 0 ≤ D.w ∧ D.w ≤ 0.3525*D.z ∧ 0 ≤ spread D.x ∧ 1/D.s = 1 + D.w ∧ D.t = D.z*D.s ∧ D.t ≤ D.z ∧ D.z - D.t = D.w*D.t ∧ 0 < D.t ∧ D.t < 4/3 ∧ D.Z₀ = D.z*D.R₀ ∧ D.m = spread D.x/D.z ∧ D.x 0 < 0.2943*(6*(1+D.w)+D.z)`.
`hI.z_pos` ✔, `hI.z_lt_of_Z₀_lt hI.Z₀_lt` ✔; `s ≤ 1` from `s_add_B_le`; `t < 4/3`: `(t+6)/(1-B) < 22/3`, `1-B ≥ s > 0`, `div_lt_iff₀`; last: `l_zero_lt` divided by `s`; `ze ≤ .13z`.

**C7** (75) the mean:
```lean
theorem reductionTest_mean_ge (hβ : 0 < β) (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    43.17 * β - 3.96 - 4 / 3 * (0.36 + 1.06125 * β) * spread D.x ≤ K.meanCoeff - K.P.κ * D.t * D.R₀
```
Set `g := (55/4 - 5*t)⁻¹`. First the closed form (verified): `K.meanCoeff = -24*K.H - 3.96 + 12.0075*β + β*(3.1*(19075/32*g - 18.75) - 15.015625*(1+7*w) + 1177225/256*(z*e)*g)` (`Pc*C₁ = 19075/32`, `(Pc*c)² = 1177225/256`; `-1.8-6G+61.25L₀ = -3.96+12.0075β`).
`h1 : 4/55*(1+4/11*z) ≤ g`, from `(55/4-5t)*(1+4/11*z) ≤ 55/4`: it equals `55/4 + 5wt - (20/11)zt` (C6: `z-t = wt`), and `t*(4/11*z - w) ≥ 0`; `le_inv_comm₀`/`div_le_iff₀`. `h2 : 4/55 ≤ g`.
Then `linarith` with the products `β*3.1*19075/32*(h1)`, `β*1177225/256*(z*e)*(h2)`, `24*β*(1+6*e)*(z-t) ≥ 0`, `107.029375*β*(z/8+1.75*z*e-w) ≥ 0`, `β*z ≥ 0`, `β*z*e ≥ 0` and `K.H` from C3. The `d`-terms agree exactly.

**C8** (45), for every `K : Comparison`:
```lean
theorem projectionCost_le {K : Comparison} (h : K.D.Coupled) (hz : 0 < K.D.z) (he0 : 0 ≤ K.D.eStar) (he : K.D.eStar ≤ 0.13) {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (h1 : (K.DH - K.D₀) * (1 - K.D.vStar) ≤ a) (h2 : K.DF - max K.D₀ K.DH ≤ p) :
    K.projectionCost ≤ K.D.R₀ * (a / (18 * K.D.s) + 0.006675 * p * K.D.z)
```
`max 0 y * (1-v) ≤ a` (`max_mul_of_nonneg`, `max_le ha h1`), `div_mul_eq_mul_div`, `div_le_div_of_nonneg_right`. Second part: `max 0 (…) ≤ p`, `Z₀ = z*R₀` (`field_simp`), `R₀ ≤ 1.78`, `v*(1-v) ≤ 1/4` (`nlinarith [sq_nonneg (v-1/2)]`), three `mul_le_mul`. `mul_le_mul_of_nonneg_left _ (0 ≤ R₀)`.

### S. `SixSphere/ReductionScalar.lean` (real numbers only; all independent)

`T` stands for `.308·A_*·d`. In every lemma the conclusion follows by `linarith` (or `nlinarith` with exactly these terms) from the listed products; the multipliers are exact, the remainder is what is left after subtracting all products (script `certs.py`).

**S0** (25) for `0 ≤ d`: `0.4 ≤ d → 0.142142*d ≤ 0.308*(21*d/(9+23*d))*d`; `0.2 ≤ d → 0.0951104*d ≤ …`; `d ≤ 0.2 → 0.4755*d^2 ≤ …`. From `.4615 ≤ 21d/(9+23d)`, `.3088 ≤ …` (`le_div_iff₀`), resp. `.4755(9+23d) ≤ 6.468` (`d ≤ .2`: `6.4668`). State them with `spreadGain x`, `d = spread x`.

For S1–S4: `hE : E = 0 ∨ E = (1.1482*z + 2.9481*d - 1.4673)/8`, `rcases hE with rfl | rfl`.
`F(P) := 0.55486*z^2 - 0.2440*z - 0.01841 + 0.155625*d + T - 0.0376875*(d*z) - z*P - z*E`.

**S1** (20) `0 < z`, `.4 ≤ d ≤ 1.35`, `.142142*d ≤ T` ⟹ `0 < F(0.0337+0.0278*z)`.
* `E = 0`: `.52706·(z-.35)²`, `.0376875·z(1.35-d)`, `1·(T-.142142d)`; remainder `-.082975+.297767d+.040364z ≥ .0361`.
* `E ≠ 0`: `.383535·(z-.15-.53d)²`, `.10773498·(d-.4)(1.35-d)`, `.0003471·zd`, `T-.142142d`; remainder `.031137+.048249d+.020773z`.

**S2** (20) `.72 ≤ z ≤ 1.6`, `0 ≤ d ≤ .4`, `0 ≤ T` ⟹ `0 < F(0.0337+0.0278*z)`.
* `E = 0`: `.52706·z(z-.72)`, `.0376875·d(1.6-z)`, `T`; remainder `-.01841+.095325d+.1017832z ≥ .0549`.
* `E ≠ 0`: `.383535·z(z-.72)`, `.4062·(z-.72)(.4-d)`, `T`; remainder `.0985756-.136839d+.0193777z ≥ .0578`.

**S3** (20) `0 < z`, `.2 ≤ d ≤ .4`, `.0951104*d ≤ T` ⟹ `0 < F(0.0196*z)`.
* `E = 0`: `.53526·(z-.232-.035d)²`, `.0002193·z(.4-d)`, `.0006556935·(d-.2)(.4-d)`, `T-.0951104d`; remainder `-.0471674+.2416494d+.0042729z ≥ .00116` (**smallest margin of the plan**).
* `E ≠ 0`: `.391735·(z-.2-.25d)²`, `.2103325·z(.4-d)`, `.0244834375·(d-.2)(.4-d)`, `T-.0951104d`; remainder `-.0321207+.1968718d+.0119735z ≥ .0072`.

**S4** (20) `.54 ≤ z ≤ .72`, `0 ≤ d ≤ .2`, `0 ≤ T` ⟹ `0 < F(0.0196*z)`.
* `E = 0`: `.53526·z(z-.54)`, `.0376875·d(1.6-z)`, `T`; remainder `-.01841+.095325d+.0450404z ≥ .0059`.
* `E ≠ 0`: `.391735·z(z-.54)`, `.4062·(z-.54)(.2-d)`, `T`; remainder `.0254596-.063723d+.0697094z ≥ .0503`.

For S5, S6: `hS : 0.73981*z^2 - 0.10534*z - 0.02455 - 0.0765*d + T - 0.04359*(d*z) - 0.0283*z^2 + 11*y ≤ 0`, `0.4755*d^2 ≤ T`, `0 ≤ d`, `0 < z ≤ .54`, `0 ≤ y` (`y = z*e`).
**S5** (12) `z < 0.32`. If `.32 ≤ z`: `.71151·z(z-.32)`, `.4755·(d-.11)²`, `.04359·d(.54-z)`, `T-.4755d²`, `11y`; remainder `-.0303036+.0045714d+.1223432z ≥ .0088`.
**S6** (12) `y < 0.0036`: `.71151·(z-.074)²`, `.4755·(d-.11)²`, `.04359·d(.54-z)`, `T-.4755d²` give `11y ≤ .0341998+.0000365z`, so `y ≤ .00312`.

**S7** (35) `r_φ`: for `β = 3/10 ∨ β = 2/5`, `0 < μ ≤ 1`, `1/μ ≤ α ≤ 1.1402`, with `G = .36+1.06125β`, `L = 58.125β`, `W = 11.16+32.73β`: `0.85 ≤ (28*G*μ + L*α)/(2*W) ∧ (28*G*μ + L*α)/(2*W) ≤ 1`.
`rcases`, `le_div_iff₀`, `div_le_iff₀`. Lower: `1 ≤ α*μ`; it suffices `1.7Wμ ≤ 28Gμ²+L` (multiply by `μ`): `β=3/10`: `18.9945μ²-35.6643μ+17.4375 = 18.9945(μ-.94)²+.04536μ+.65396`; `β=2/5`: `21.966μ²-41.2284μ+23.25 = 21.966(μ-.94)²+.06768μ+3.8408`.
Upper: `28G+1.1402L ≤ 2W`: `38.8767 ≤ 41.958`, `48.4757 ≤ 48.504`.

### R. `SixSphere/ReductionRows.lean`

**R1** (90) generic in `K : Comparison`; `L₂ := 0.098*spread K.D.x + 0.036 + (0.146+0.056*(K.D.x 0-2))*K.D.θ`:
```lean
theorem even_degrees_ge {K : Comparison} (h : K.D.Coupled) (hd : 0 ≤ spread K.D.x) {κ₄ p₄ p₆ ρ₆ r M M' : ℝ} (hκ : 0 ≤ κ₄) (hp : 0 ≤ p₄) (hp' : 0 ≤ p₆) (hρ : 0 ≤ ρ₆) (hr : 0 ≤ r) (hM : 0 ≤ M) (hV : 0 ≤ K.Vc)
    (a2 : K.A 2 ^ 2 ≤ 4 * r * κ₄) (a4 : (K.A 4 * K.D.x 0 / 8) ^ 2 ≤ p₄ * p₆) (a6 : (K.A 6 * K.D.x 0 / 8) ^ 2 ≤ ρ₆)
    (a8 : ∀ j, 8 ≤ j → (K.A j * K.D.x 0 / 8) ^ 2 ≤ (0.07 * sphericalEigenvalue 6 j) ^ 2)
    (q4 : κ₄ + p₄ ≤ K.Q 4 - K.Vc) (q6 : 1 + p₆ ≤ K.Q 6 - K.Vc) (q8 : 0.07 * 104 + ρ₆ ≤ K.Q 8 - K.Vc)
    (q10 : ∀ j, 10 ≤ j → 0.14 * sphericalEigenvalue 6 j ≤ K.Q j - K.Vc)
    (hA : ∀ j, 2 ≤ j → |K.A j| ≤ M * sphericalEigenvalue 6 j) (hQ : ∀ j, 4 ≤ j → K.Q j ≤ M' * sphericalEigenvalue 6 j) :
    -(r * L₂ * K.D.q 2) ≤ (∑' i : ℕ, K.Q (2*i+4) * K.D.q (2*i+4)) - K.Vc * K.D.U + ∑' i : ℕ, K.A (2*i+2) * K.D.N (2*i+2)
```
P2 with `q i := D.q (2*i+2)`, `c := r*L₂*D.q 2`, `f i := (K.Q (2*i+4) - K.Vc) * D.q (2*i+4)`, `g i := K.A (2*i+2) * D.N (2*i+2)`, weights by pattern matching (local `let` with `fun | 0 => … | 1 => … | 2 => … | i+3 => …`):
`u = r*L₂, p₄, 1, .07λ_{2i+8}`; `v = κ₄, p₆, ρ₆, .07λ_{2i+8}`. `L₂ ≥ 0`: `θ ≥ 0`, `X ≥ 0` (`.146-.112 > 0`).
* `hg 0`: P1 with `L = L₂`, `h.N_two` (`mul_comm`), `a2` times `L₂`. `hg (i+1)`: P1 with `L = X²/16`; `N² ≤ X²/16·(qq')` from `h.N_le` (`sq_le_sq'`, `Real.sq_sqrt`); `a4, a6, a8` (`A²X²/16 ≤ 4uv` is `4·(AX/8)² ≤ 4uv`).
* `hf 0, 1, 2`: `q4, q6, q8` times `q ≥ 0`. `hf (i+3)` (degree `2i+10`): `.07λ_{2i+10}+.07λ_{2i+8} ≤ .14λ_{2i+10}`.
* `sf`: P3, `n = 4`, with `0 ≤ K.Q j - K.Vc ≤ M'λ_j` for `j = 2i+4` (lower bound: `q4`, `q6`, `q8`, `q10` by cases `i = 0, 1, 2, i+3`; upper bound: `hQ`, `hV`). `sg`: P4.
* `U`: `D.U = ∑' i, D.q (2*i+4)` is `rfl`; `D.q` even is summable (P3 with `c = 1`, `1 ≤ λ_j`), `sub_mul`, `Summable.tsum_sub`, `tsum_mul_left`.
Index arithmetic: `2*(i+1)+2 = 2*i+4` holds by `rfl`/`by ring`; use `show` or `congrArg`; keep `sphericalEigenvalue 6 (2*i+8)` folded and prove the two needed inequalities as separate `have`s with `push_cast; nlinarith`.

**R2** (60) row one: `β = 3/10`, `σ = 3`, any `C`, `D.x 0 ≤ 2.6`, `spread D.x ≤ 1.35`: `-(19.5*L₂*D.q 2) ≤ (the even sums of R1)`, and `1.4673 - 1.1482*D.z - 2.9481*spread D.x ≤ K.Q₂ - K.Vc - 19.5*L₂`.
R1 with `(κ₄,p₄,p₆,ρ₆,r) = (5.908, 1.55, 19.5, 12.02, 19.5)`. Numbers (`G = .678375`, `L₀ = .09`, `J = 1.863`): `K.H ≥ .3760416+.0376875d`, `K.Vc = .66017766d ≤ .6602d`; `A_2, A_4, A_6 = -21.465, -16.785, -10.665`;
`Q_4-V_c ≥ 8.19275-.4793d ≥ 7.545` (need `7.458`); `Q_6-V_c ≥ 20.7621+.6513d` (need `20.5`); Q_ge at `λ = 104`: `≥ 23.69` (need `19.3`); `λ ≥ 150`: `.406λ-18.54 ≥ .14λ`.
`a8`: `|A_j| ≤ .2λ_j` for `j ≥ 8` (`.02j²-.26j+24.705 ≥ 0`: `sq_nonneg (j-6.5)`; `.38j²+2.26j-24.705 ≥ 0` for `j ≥ 8`), times `X/8 ≤ .325`; `abs_le_abs`/`sq_le_sq'`. `hA`: `M = 40` (`|A_j| ≤ .18j²+1.26j+24.705`, `14 ≤ λ_j`). `hQ`: Q_le.
Second claim: C4 for `Q₂`: constant `6.3197727-.5·.3·2.6-3.7604167-.702 = 1.467356`; `z`: `1.0635194+.24·.3525 = 1.1481194`; `d`: `.376875+.6601777+1.911 = 2.9480527`; `θ`: `3.6040106-19.5(.146+.056(X-2)) ≥ .1018` (product `θ*(2.6-X) ≥ 0` with coefficient `1.092`, and `θ ≥ 0`).

**R3** (60) row two: `β = 2/5`, `σ = 2`, `D.x 0 ≤ 2.27`, `spread D.x ≤ 0.2`: the same with `(κ₄,p₄,p₆,ρ₆,r) = (8.654, 1.55, 25, 18.56, 19.5)` and `1.9364 - 1.5309*D.z - 3.6703*spread D.x ≤ K.Q₂ - K.Vc - 19.5*L₂`.
Numbers (`G = .7845`, `L₀ = .12`, `J = 2.484`): `K.H ≥ .5013888+.0435833d`, `K.Vc = 1.32335888d ≤ 1.3234d`; `A_2, A_4, A_6 = -25.98, -21.3, -15.18`; `Q_4-V_c ≥ 10.5524-1.1142d ≥ 10.329` (need `10.204`); `Q_6-V_c ≥ 26.60` (need `26`); degree 8: `≥ 33.0` (need `25.84`).
`Q₂`: `8.1063636-.454-5.0138889-.702 = 1.9364747`; `z`: `1.4180258+.32·.3525 = 1.5308258`; `d`: `.4358334+1.3233589+1.911 = 3.6701923`; `θ`: `3.5093475-19.5(.146+.056(X-2)) ≥ .36`.

**R4** (80) row one, assembled:
```lean
theorem rowOne_ge (h : D.Coupled) (hI : D.toSixScalars.InitialBounds) {C P : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 0.0782)
    (hP : (reductionTest (3/10) 3 C D).projectionCost ≤ D.R₀ * P) :
    ∃ E, (E = 0 ∨ E = (1.1482 * D.z + 2.9481 * spread D.x - 1.4673) / 8) ∧
      0.55486 * D.z ^ 2 - 0.2440 * D.z - 0.01841 + 0.155625 * spread D.x + 0.308 * spreadGain D.x * spread D.x - 0.0376875 * (spread D.x * D.z) - D.z * P - D.z * E
        ≤ D.z * (reductionTest (3/10) 3 C D).sum
```
`E := max 0 (…)/8`, first claim by `max_choice`/`le_total`. Unfold `Comparison.sum` once (`simp only [Comparison.sum]`), name the blocks (`set`/`generalize` for `K.H, K.Q₂, K.meanCoeff, K.projectionCost, K.Vc`, both `tsum`s, `D.rOdd`).
(1) `K.P.β*K.F₀ - .66 ≥ -.2440+.55486z-.01841/z` (C3; exact: `.24399878, .55486074, .01840909`); (2) the coefficient of `D.m = d/z` is exactly `.155625+.308A_*-.0376875z`; (3) `D.rOdd ≥ 0` (`tsum_nonneg`, `λ_{2i+5} ≥ 24`), `K.H-.10-.13(X-1) ≥ .068`;
(4) C7: coefficient of `e` before costs `≥ 5.991-.9045d`; (5) R2 and `(Q₂-V_c-19.5L₂)q_2 ≥ -8E·q_2 ≥ -E·R₀` (`8q_2 ≤ R₀`: `8q_2+30U = R₀v ≤ R₀`, `U ≥ 0`); (6) `e*(5.991-.9045d-6P-6E) ≥ 0`: `P ≤ .0782`, `E ≤ .5438` by `z ≤ 1.6`, `d ≤ 1.35`; total `≥ 1.03`.
So `K.sum ≥ -.2440+.55486z-.01841/z+(…)·(d/z)-P-E`; multiply by `z` (`mul_le_mul_of_nonneg_left`, `z*(d/z) = d`, `z*(0.01841/z) = 0.01841` by `field_simp`).

**R5** (70) row two: for `D.x 0 ≤ 2.27`, `D.z ≤ 0.54`, `spread D.x ≤ 0.2`, `hP : (reductionTest (2/5) 2 C D).projectionCost ≤ D.R₀ * (0.0283 * D.z)`:
`0.73981*z^2 - 0.10534*z - 0.02455 - 0.0765*d + 0.308*spreadGain D.x*d - 0.04359*(d*z) - 0.0283*z^2 + 11*(z*e) ≤ z * (reductionTest (2/5) 2 C D).sum`. As R4; the `q_2` coefficient is `≥ 1.9364-.8267-.7341 > 0`, drop it.
(exact: `.10533170, .73981432, .02454545`; `m`: `-.0765+.308A_*-.0435833z`; `e`: `11.308-1.046d-6·.0283z ≥ 11.007`.)

### T. `SixSphere/FirstReduction.lean`

Imports: `SixSphere/{AngularInverse, CoupledScalars, ReductionRows, ReductionScalar, LengthMoments}`.

**T1** (35) `theorem lengthMean_bounds {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hX : ∀ i, x i ≤ 2.6) (hsum : ∑ i, x i = 7) : 0 < lengthMean x ∧ lengthMean x ≤ 1`.
`φ = firstLength x ξ`, `φ² = ∑ x_iξ_i² ≤ 2.6∑ξ_i² = 2.6`, so `φ ≤ 2` and `φ²/2 ≤ φ ≤ (1+φ²)/2`; `∫φ² = ∑ x_i/7 = 1` (`sphere_inner_moment 6` ✔ with `a = b = EuclideanSpace.single i 1`). `integral_mono`, continuity of `φ` (`Real.continuous_sqrt.comp`, `integrable_sphere_of_continuous` ✔). (If [II.3] M0 exists, take `≤ 1` from there.)

**T2** (30) `theorem isLinearBound_trivial {r : ℝ} (hr : 2 ≤ r) : IsLinearBound u r (12.25 * r)`. `intro b`; `0 ≤ ∫ gradNormSq (homExt u) ξ * ⟪ξ,b⟫²` (`integral_nonneg`, `gradNormSq_nonneg` ✔ in `Link/Hessian.lean`), `mul_nonneg`, `linarith`. For `r = 7`: `12.25*7 = 85.75`, `firstTest.r = 7` is `rfl`.

**T3** (40) under the hypotheses of the target, for `β = 3/10 ∨ β = 2/5` and any `σ, C`: `lengthVariance x (reductionTest β σ C (sixHarmonics u x)).rφ ≤ 0.018 * spread x`.
`(lengthVariance_le h1.x_nonneg h1.sum_x (fun i => (hF.antitone (Fin.zero_le i)).trans h1.X_lt.le) h1.spread_lt.le).1 _ lo hi`. For `lo, hi`: unfold `Comparison.rφ`, C2, `mul_div_assoc`, S7 with `μ = lengthMean x`, `α = lengthWeight s x/√s`.
`(angular_inverse_estimates hu.toIsSmoothLink hu.harmonic hF hs ht h1.spread_lt.le).1`: `√s/μ ≤ a_*` gives `1/μ ≤ α` (`div_le_div_of_nonneg_right`, `√s > 0`); `a_* ≤ √(s(1+2d/9)) ≤ 1.1402√s` (`Real.sqrt_le_iff`, `1.1402² = 1.30005604 ≥ 1.3 ≥ 1+2d/9`, `Real.sq_sqrt`).

**T4** (60)
```lean
theorem reductionTest_sum_nonpos (hu …) (hF …) (h1 …) (h12 …) {β σ C : ℝ} (hβ : β = 3/10 ∨ β = 2/5) (hσ : 0 < σ) (hC : 0 < C) (hC' : C ≤ 0.17)
    (hI : IsInverseMomentConstant (firstHarmonicMass u) x C) : (reductionTest β σ C (sixHarmonics u x)).sum ≤ 0
```
`h12 _ hadm hlin`. `Admissible` with C2: `β, σ, κ > 0`; `u₀ = 1/10`; `C_moment := hI`; `L₀_le : .75β ≤ 6.21β`; `Af_pos`; `DH_le : 14.085β ≤ (89703/3208)β`; `G_pos`; `Dm'_nonneg`; `Dm'_le : 5β ≤ 9.15β`; `variance_le` := T3;
`D₀_nonneg`: `G/C ≥ G/.17 = (.36+1.06125β)/.17 ≥ (72075/16384)β ≥ (72075/16384)βv` (`div_le_div_of_nonneg_left`; `6.2426 > 4.3992`).

**T5** (45) rows A and B: `theorem spread_lt_and_z_lt … : spread x < 0.20 ∧ (sixScalars u x).z < 0.54`.
`hD := coupled_sixHarmonics …` (`0 ≤ x 0` from `h1.x_nonneg 0`). **A**: `hsum := T4 (β := 3/10) (σ := 3) (C := 0.17)` with `(inverseMomentConstant_table h1.x_nonneg h1.sum_x).1 (x i ≤ 2.6) h1.spread_lt.le h1.s_gt.le`.
Projection: C8 with `a = .46`, `p = 4.1632`. `h1`: `D₀ = 3.9904411…-1.3197326…v`, i.e. `(14.085·.3 - .678375/.17 + (72075/16384)·.3v)(1-v) ≤ .46`: `1.3197327(v-.411)² ≥ 0`, `v ≤ 1`: `nlinarith [sq_nonneg (v-0.411)]`. `h2`: `D_F-D_H = 4.16318`, `le_max_right`.
`a/(18s) = .46(1+w)/18 ≤ .46·1.318/18 = .033683 ≤ .0337`; `.006675·4.1632 = .0277894 ≤ .0278`; so `hP` of R4 holds with `P = .0337+.0278z ≤ .0782`. R4, `z*K.sum ≤ 0`. By contradiction: `.4 ≤ d` contradicts S1 (S0), else `.72 ≤ z` contradicts S2. Hence `d < .4`, `z < .72`.
**B**: `s ≥ .797` (`w ≤ .3525z ≤ .2538`, `1/s = 1+w`); table item 2 gives `C = .10`; C8 with `a = 0`, `p = 2.9247`: `D₀ ≥ 6.78375-1.31974 = 5.46401 ≥ D_H = 4.2255`, `D_F = 8.388685`, `le_max_left`; `P = .0196z`. `.2 ≤ d` contradicts S3, else `.54 ≤ z` contradicts S4.

**T6** (45) row C: `theorem z_lt_and_mean_lt … : z < 0.32 ∧ z * eStar < 0.0036`, from T5. `s ≥ .84` (`w ≤ .19035 ≤ 1/.84-1 = .190476`; margin `.00013`, use exactly `w ≤ 0.3525*z`), table item 3, `X ≤ 2.27` (C6), C8 with `a = 0`, `p = 4.228`: `D₀ ≥ 8.7166666-1.7596436 = 6.957023 ≥ D_H = 5.634`, `D_F = 11.184913`, `.006675·4.228 = .0282219 ≤ .0283`. R5, S0 (third), S5, S6.

**Target** (25) `z_lt, spread_lt`: T5, T6. `mean_lt`: `B/s = z*eStar` (`field_simp`, `t ≠ 0`). `w_lt`: `hD.w_le`. `X_lt`: last item of C6 with `w < .0463`, `z < .32`.

## 4. The shared file `HarmonicMap/SixSphere/CoreUses.lean` (for II.5 and II.D; not used by II.4)

The statements are those of [II.D] §3.1, so that II.D can use them verbatim; II.5 can use them in place of its X1, G2, E3 (numbers below). `P1, P2` of §3 are the absorption (E.26). `μ = sphereMeasure (𝔼 6)`, `s = firstHarmonicMass u`, `B = ‖sphereAverage u‖²`, `t = linkEnergy u - 6`.
Imports: `Link/{DegreeMass, ArrayCurrent, Stress, SingularValues}`, `Sphere/{CurrentOperator, QuadraticMoment}`, `Defs/ComparisonCore`, `SixSphere/{NormalizedFrame, DegreeCoupling}`. CU1a, CU1c, CU2, CU3b, CU3d, CU4, CU5 are independent of each other. About 470 lines.

**The mathematics of (E.AX).** `f = ⟪ξ,b⟫`, `‖b‖ = 1`, `W = f u`. `|dW|² = |df|²+f²|∇u|²`, so `∫|dW|² = 6/7+∫f²|∇u|²`; `∫|W|² = 1/7`. `Π₀W = A b/7`; `‖Π₁W‖² ≤ (4/7)B+(16/63)n₂`: only degrees 0 and 2 of `u` reach degree 1. The gap `λ_j ≥ 14` (`j ≥ 2`), `λ_1 = 6` gives
`6/7+∫f²|∇u|² ≥ 14/7-14‖A b‖²/49-8((4/7)B+(16/63)n₂)`. Times 7. The paper's `(√B+√(4n₂/3))²` is replaced by `4B+(16/9)n₂` (it is `≤` that by Cauchy), which avoids square roots; the loss is harmless in II.5 and II.D.

**CU1a** (45, abstract) with `[∀ j, (H j).HasOrthogonalProjection]`, `hm : HarmonicLadder 6 H m`:
`‖(H 1).starProjection (m U)‖ ^ 2 ≤ 4/7 * ‖(H 0).starProjection U‖ ^ 2 + 16/63 * ‖(H 2).starProjection U‖ ^ 2`.
`q := (H 1).starProjection (m U)`; `hm.succ 0 q hq` gives `m q = p + r`, `p ∈ H 2`, `r ∈ H 0`, `9‖p‖² = ‖q‖²+5‖r‖²`. `‖q‖² = ⟪q, m U⟫ = ⟪m q, U⟫ = ⟪p, Π₂U⟫+⟪r, Π₀U⟫ ≤ ‖p‖n₂+‖r‖n₀` (`hm.symm`, `inner_eq_inner_proj` ✔ in `Analysis/HarmonicLadder.lean`).
`7‖r‖² ≤ ‖q‖²` as in `down_one_le` ✔ (`hm.zero r hr`, `sq_le_of_adjoint` ✔), hence `‖p‖² ≤ (4/21)‖q‖²`. `‖r‖n₀ ≤ (7/8)‖r‖²+(2/7)n₀²` (`sq_nonneg (7*‖r‖-4*n₀)`), `‖p‖n₂ ≤ (63/32)‖p‖²+(8/63)n₂²` (`sq_nonneg (63*‖p‖-16*n₂)`). Sum: `‖q‖² ≤ (1/8+3/8)‖q‖²+(2/7)n₀²+(8/63)n₂²`; `linarith`.

**CU1b** (25) for `hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ`, `‖b‖ = 1`: `harmonicComponentSq 6 1 (fun ξ => ⟪(ξ : 𝔼 6), b⟫ * g ξ) ≤ 4/7 * harmonicComponentSq 6 0 g + 16/63 * harmonicComponentSq 6 2 g`.
`harmonicComponentSq_eq_normSq` ✔, `sphereMul_toLp` ✔, `harmonicProj_of_ae_eq` ✔, `sphere_harmonicLadder hb` ✔, CU1a.

**CU1c** (20) `14 * (∫ ξ, g ξ ^ 2 ∂μ) - 14 * harmonicComponentSq 6 0 g - 8 * harmonicComponentSq 6 1 g ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂μ`. `integral_gradNormSq_ge_degrees` ✔ (`SixSphere/OmittedColumns.lean`: `36∫g²-36N₀-30N₁-22N₂-12N₃ ≤ ∫|∇g|²`) and `sum_harmonicComponentSq_le hg 4` ✔ (`N₀+N₁+N₂+N₃ ≤ ∫g²`), with `N₂, N₃ ≥ 0`: `linarith`
(`36∫g²-36N₀-30N₁-22N₂-12N₃ = 14∫g²-14N₀-8N₁+22(∫g²-N₀-N₁-N₂-N₃)+10N₃`).

**CU1d** (60, after CU1b, CU1c) **(E.AX)**
```lean
theorem energy_linear_ge (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼 6} (hb : ‖b‖ = 1) :
    8 - 2 * ‖firstHarmonic u b‖ ^ 2 - 8 * (4 * ‖sphereAverage u‖ ^ 2 + 16 / 9 * degreeMass u 2)
      ≤ 7 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
```
`c α := EuclideanSpace.single α 1`, `h α ξ := (0 + ⟪ξ,b⟫) * ⟪u ξ, c α⟫`. `integral_gradNormSq_linear_mul_height hu hharm b 0 (c α)` ✔ (`SixSphere/LinearHeight.lean`): smoothness and `∫|∇h α|² = ∫⟪u,cα⟫²(⟪ξ,b⟫²|∇u|²+1-⟪ξ,b⟫²)`; sum over `α` with `∑_α⟪u ξ,cα⟫² = 1` (`EuclideanSpace.real_norm_sq_eq`, `integral_finsetSum`): `∫|∇u|²⟪ξ,b⟫²+6/7` (`sphere_inner_moment` ✔).
CU1c for `h α`, summed: `∑∫(h α)² = 1/7`; `N₀(h α) = (∫h α)² = ⟪A b,cα⟫²/49` (`harmonicComponentSq_zero` ✔, `sphere_integral_inner_mul_inner` ✔), sum `‖A b‖²/49`; `N₁(h α) ≤ (4/7)N₀(u_α)+(16/63)N₂(u_α)` (CU1b), `∑N₀(u_α) = B` (`harmonicComponentSq_inner` ✔ .1), `∑N₂(u_α) = degreeMass u 2` (definition). `linarith`.
(`hharm` is needed only for the cited lemma; II.D states it without `hharm`, both call sites have it.)

**CU2** (25) `theorem isLinearBound_of_unit {r c₀ Df : ℝ} (hr : 2 ≤ r) (h : ∀ b : 𝔼 6, ‖b‖ = 1 → c₀ ≤ 7 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2 ∂μ) (hD : 12.25 * r - (r - 2) * c₀ ≤ Df) : IsLinearBound u r Df`.
`b = 0`: both sides `0` (`simp`). Else `b = ‖b‖ • b'`: `⟪ξ,b⟫² = ‖b‖²⟪ξ,b'⟫²`, `integral_const_mul`, `∫⟪ξ,b⟫² = ‖b‖²/7`. With `M = ∫|∇u|²⟪ξ,b'⟫²`: need `12.25r/7-(r-2)M ≤ Df/7`; `linarith [mul_le_mul_of_nonneg_left (h b') (r-2 ≥ 0)]`, then multiply by `‖b‖²`.
**Values.** II.5 (`r = 7`): `‖A b‖² ≤ s x₀ ≤ 1.95`, `B ≤ .0036`, `n₂ ≤ 1-s-B ≤ .0443`: `c₀ = 8-3.9-8(.0144+.0788) = 3.354`, `85.75-5c₀ = 68.98 ≤ 70` ✓. II.D (`r = 6`): `c₀ = 8-3.68-8(.0144+.0411) = 3.876 ≥ 3.8125`, `73.5-4·3.8125 = 58.25` ✓.
**Optional** (40): `IsLinearBound u 7 77.6` under stability and (E.1), the paper's value. `M' = 7M`: `36l ≤ 7(.394E)M'`, `l = ‖A b‖²`: Cauchy–Schwarz for `∫|∇u|²⟪u,A b⟫⟪ξ,b⟫ = (6/7)l` (`integral_gradNormSq_mul_inner_mul_inner` ✔, `sq_integral_le_of_sq_le` ✔ as in `axis_bounds` ✔) and `projection_energy_lt` ✔; with
`M' ≥ 8-2l-8(7/3)(1-s)`, `E < 22/3`, `1-s < .241`: `M' ≥ 47268/28669 = 1.6487 ≥ 1.63`. Not needed by any plan; do not prove it.

**CU3a** (25, after CU1d) `∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ ≤ 1/7 + (linkEnergy u - 6)/2 + 5/7 * (firstHarmonicMass u * x i) + 20/7 * (4 * ‖sphereAverage u‖ ^ 2 + 16/9 * degreeMass u 2)`.
`conformalField_stress hu hharm (e i)` ✔ (`d = 6`: `2G_i+5M_i = E`), CU1d for `b = e i`, `‖A e_i‖² = s x_i` (`hF.inner_firstHarmonic i i`). `G_i = E/2-(5/2)M_i ≤ 3+t/2-(5/14)(8-2s x_i-8(…))`. In II.5: `≤ .5691+(5/7)s x_i ≤ .57+(5/7)s x_i` ✓ (margin `.0009`).

**CU3b** (55) for `T` with `∑ i, x i * T.p i = 0`:
`∫ ξ, currentPairing (d := 6) u (fun ζ => corrMap u e T ζ) (corrMap u e T) ξ ∂μ ≤ -(s/7) * ∑ i, (x i * T.p i) ^ 2 + 7/8 * (t + 6*B) * T.correction x`.
`(integral_currentPairing_clm_bounds hu.contDiffOn (corrMap u e T) e).2` ✔ (`Link/ArrayCurrent.lean`). `corrMap (e i) = T.p i • V (e i)` ([II.3] F1), `A = √s • V`, `normalized_frame` ✔(P2 file): `⟪A e_i, corrMap e_j⟫ = if i = j then √s x_i p_i else 0`; so the squared trace vanishes and the double sum is `s∑(x_ip_i)²`.
Series, for `b = corrMap (e i)`, `c_j = harmonicComponentSq 6 (j+2) ⟪u,b⟫`: `∑'(j+7)c_j = ∑'(j+2)c_j+5∑'c_j ≤ (2R+.1Y)+5R ≤ (7/8)(8R+Y) ≤ (7/8)‖b‖²(t+6B)`, `R = residualMass u b`, `Y = residualExcess u b ≥ 0`: `tsum_degree_mul_le` ✔, `(hasSum_degree_tail _).1` ✔ with `harmonicComponentSq_inner` ✔ and
`integral_component_eq` ✔ .1 (`∑'c_j = R`), `residual_le_total` ✔ .2, `residualExcess_nonneg` ✔ (`Link/DegreeMass.lean`, `Link/Residual.lean`). `‖b‖² = x_ip_i²`. Exchange `∑'` and `∑ i`: `Summable.tsum_finsetSum`, as in block `g6` of `SixSphere/SecondMatchedTest.lean`.

**CU3d** (30) `∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2 ∂μ ≤ x i * (s * x i / 7 + (1 - s))`. `integral_component_eq` ✔ .1 with `b = V (e i)`: `⟪ū,b⟫²+‖Aᵗb‖²/7+residualMass u b`; `‖Aᵗ b‖² = s x_i²` (`Aᵗ V e_i = √s x_i e_i`); `⟪ū,b⟫²+residualMass u b ≤ ‖b‖²(B+∫‖linkResidual u‖²) = x_i(1-s)`
(pointwise Cauchy–Schwarz; `sphere_pythagoras` ✔ as in `energy_splitting`). It is also the inner step of [II.3] F7.

**CU3c** (60, after CU3a, b, d)
```lean
theorem diagSquare_le (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) {T : TestCoeffs}
    (hr : 1 ≤ T.r) (hk : T.r - 1 ≤ 4.5 * T.kZ) (h0 : ∑ i, x i * T.p i = 0) :
    diagSquare u e x T ≤ T.correction x * ((1 + 0.75 * T.r) + (T.r - 1) * (1 - firstHarmonicMass u)
        + 2.25 * T.kZ ^ 2 * (1/7 + (linkEnergy u - 6)/2 + 20/7 * (4 * ‖sphereAverage u‖ ^ 2 + 16/9 * degreeMass u 2)) + (4.5 * T.kZ - (T.r - 1)) * (7/8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2)))
      + firstHarmonicMass u / 7 * ((T.r - 1) + 11.25 * T.kZ ^ 2 - (4.5 * T.kZ - (T.r - 1))) * ∑ i, (x i * T.p i) ^ 2
```
`diagSquare` as in `Defs/ComparisonCore.lean`. Bound the three sums separately: `∑p_i²YV_i ≤ (1-s)T_p+(s/7)∑(x_ip_i)²` (CU3d times `p_i² ≥ 0`, `Finset.sum_le_sum`), `∑x_ip_i²G_i ≤ (…)T_p+(5s/7)∑(x_ip_i)²` (CU3a times `x_ip_i² ≥ 0`), CU3b times `4.5k_Z-(r-1) ≥ 0`; `2.25·5 = 11.25`; `linarith`.

**CU4** (45) `tail_ge` ([II.5] E3), for `K : Core`, `cost`, `j` with `M_j ≤ 2j/(2j+7)·q_j`, `cost j ≤ 17/8·x₀·q_j`, `0 ≤ q_j, K.L₀, K.G, K.JStar`:
`[K.H(λ-24)+.3(λ-6)+8K.G+K.JStar+K.L₀(36.25+100/ν) - 2j/(2j+7)·(.27λ+5.22+8K.G+K.JStar+K.L₀(36.25+12.5/ν)) - (85/8)·x₀·K.L₀]·K.D.q j ≤ K.tail cost j`. The bracket at `M_j` is `≥ 0`: `mul_le_mul_of_nonneg_left hM`, `5·17/8 = 85/8`, `linarith`.
**CU5** (30) degree four with (E.ZD), `hM : K.D.M 4 = 8/15*(K.D.q 4 - y)`, `hc : cost 4 ≤ 0.20*x₀*K.D.q 4 + 5.90*y`, `0 ≤ y` (`y = θ₄q_4`: `theta_mul` of [B3] D7; `y ≥ 0` is `degree_coupling` .2 at `j = 4`), `K.L₀ ≤ 0.79`:
`(12*K.H + 1.032 + 56/15*K.G + 7/15*K.JStar + K.L₀*(19.25 - x₀)) * K.D.q 4 ≤ K.tail cost 4`. Exact difference: `(7.968+(64/15)G+(8/15)J-10L₀)·y` plus `5L₀·`(slack of `hc`).
**CU6** (45) `Summable fun i => K.tail cost (2*i+4)` from `|D.M j| ≤ c·D.q j`, `0 ≤ cost j ≤ (17/8)x₀·D.q j`, `D.Coupled`: `|K.tail cost j| ≤ M·λ_j·q_j`, P3's argument. (If [II.3] E6 is there, skip.)

**Use of P1, P2 for (E.26) in II.5 and II.D:** `f i = K.tail cost (2*i+4) - ch*D.q (2*i+4)`, `g i = K.A (2*i+2)*D.N (2*i+2)`, `q i = D.q (2*i+2)`, `c = (K.Q₂ - ch')*D.q 2`; weights as in [II.5] E9 (`r₂L₂, g₄, 1, .047λ` / `h₄, h₆, r₆, .047λ`) and [II.D] M-group. P2 replaces [II.5] E2 and needs fewer summability hypotheses.

## 5. Numerical checks (scripts in `p2/py/II.4/`, run with `sh run.sh <file>`)

* `defs.py`: literal transcription of `Defs/SixSphereComparison.lean` in fractions. `ids.py`: every equality of §2 Step 1, C2–C4, C7 (closed form) for 60 random exact data: exact.
* `pieces.py` (exact fractions, 2,500 points per row: corners `{0, max}` and random interior in all of `z, d, X, e, w, v, θ`): minimum of (left − right) for every inequality:

| inequality | A | B | C |
|---|---|---|---|
| `V_c` bound (coefficient of `d`) | `2.2e-5` | same | `4.1e-5` |
| C7 mean | `.0081` | `.0058` | `.0039` |
| projection, `P - 𝒟/R₀` | `.0032` | `2e-5` | `3e-5` |
| `q_2` coefficient (R2, R3) | `8e-5` | `6e-5` | `9e-5` |
| `Q_4 - V_c - p₄ - κ₄` | `.096` | `.55` | `.130` |
| `Q_6 - V_c - 1 - p₆` | `.38` | `.27` | `.63` |
| degree 8, degrees `≥ 10` | `18, 39` | `17.8, 39` | `21.8, 55` |
| `1.55p₆-(XA_4/8)²`, `ρ₆-(XA_6/8)²` | `.467, .0060` | same | `2.22, .0070` |
| `H-.10-.13(X-1)` | `.071` | `.068` | `.237` |

* `certs.py`: the certificates S1–S6 expanded exactly; remainders as listed in §3. `scan.py`, `full.py`: minimization of the unreduced lower bound over each excluded region (random start, local search): `.182, .094` (A), `.0129, .0192` (B), `.042` (C).
* `full_check.py`: `K.sum` from the definition with finite sequences `q_2 … q_10`, `N_j` at the extreme values allowed by (E.PL), (E.27), 4,000 samples per row, against the reduced bound of Step 5: minimum difference `.030, .008, .020` (never negative).
* `misc.py`: P2 on 4,000 random data; S7 (`r_φ ∈ [.8675, .9266]`, `[.9318, .9995]`); CU5 and Q_ge identities; the values of `D_f` in CU2. `axpoly.py`: CU1c and the two-degree formula for `Π₁(fu)` on random polynomials, exact. `diag.py`: CU3a and CU3c on three true harmonic maps `S⁶ → S^k` (scripts of `py/II.3`): hold.

**Constants of the paper, lines 1677–1917:** all check (tables at 1691–1698, 1719–1724, 1828–1833; (E.14)–(E.16)). The tightest place of the paper's own route is the end of row C: `8.65·.0036 = .03114` against `.02482+.129²/(4·.666) = .03107`. Lines 1508–1519: `1.6487 > 1.63` ✓.

## 6. Risks

1. **Unfolding.** `Comparison.sum` with `firstTest` inside is large. Rewrite with C1–C4 once, then `generalize` `K.H, K.Q₂, K.projectionCost, K.Vc, K.meanCoeff` and the two `tsum`s before `linarith`. Never `simp` with all definitions at once in R4, R5.
2. **Decimals.** `β := 3/10`, `2/5` as rational literals; put decimals through `norm_num` before `linarith` if it reports a parsing problem.
3. S3 (`.0012`), the `s ≥ .84` step (`.00009` in `s`), and the `q_2`, `V_c`, projection constants (`1e-5`): do not round further. All other margins are large. If one constant fails in Lean, S3 tolerates raising `P` from `.0196z` to `.020z` (same squares, margin still `.0011`), and `σ` may be changed in row A, B up to `3.9` (Step 5 (6)).
4. The definitions use `max 0 (…)`, not `(…)₊`; `Comparison.projectionCost` contains `R₀` as a factor and `Z₀ = zR₀` again inside.
5. `K.P.Vφ = 0.018 * spread D.x` depends on `D`: this is why `reductionParams` takes `d` as an argument.
6. `degree_coupling` .1 has `√(q_j q_{j+2})`; square it only once (R1).
7. `Coupled` repeats facts of [II.3] E5, E6 and [B45] B4. If II.3 is finished first, L1 is a collection of citations.
8. PART2_PLAN: add to the entry of II.4 the dependencies II.B.5 (bounds of `a_*`) and `DegreeSums`; delete "(E.AX)" for II.4.
