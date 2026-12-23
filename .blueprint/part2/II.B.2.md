# Plan II.B.2 — `third_harmonic_inequality`

Target file: `D:/27621/lean/HarmonicMap/HarmonicMap/SixSphere/ThirdHarmonic.lean`. Paper: main.tex 2998–3125, notation 1350–1374, second use 4020–4177.
**No Lean was run for this plan.** Code is a guide. Names marked ✔ were found by grep in the repository or in Mathlib at the pin.
**Runs after II.B.1.** The lemmas listed in §3.0 come from `plans/II.B.1.md`; if II.B.1 changes a name or a statement, adapt the calls.

## 0. Target and verdict

```lean
theorem third_harmonic_inequality {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    -0.66 + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z) * (sixHarmonics u x).m
        + 0.02 * spread x * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
        - (0.10 + 0.13 * (x 0 - 1)) * (sixHarmonics u x).rOdd
        + 0.36 * (sixHarmonics u x).deltaPhi
        + (∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * (sixHarmonics u x).q (2 * i)
          + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
              - 2.1)
            * (sixHarmonics u x).M (2 * i)
          + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)))
        + 0.308 * (sixHarmonics u x).m * (3 - 2 * spreadGain x) ^ 2 / 3
          * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
      ≤ 0
```

**Verdict: TRUE exactly as stated. Do not change it.** All hypotheses are used (`hharm` in the third spectral identity). Stability is not needed. `d = 0` needs no extra
hypothesis: then `x_i = 1`, `m = 0`, `pairAverage = 0`. There is no rounding anywhere: every decimal is an exact consequence of the identities below.
It was tested on two genuine non-trivial harmonic maps `S⁶ → S⁶` (rotationally symmetric, `E = 6.24928` and `6.250`): left side `-0.0556`, `-0.0653` (§4).

## 1. Translation

`𝔼 6 = EuclideanSpace ℝ (Fin 7)`, `𝓛 6 = Lp ℝ 2 (sphereMeasure (𝔼 6))`, `H_j = sphericalHarmonic 6 j`, `P_j = (H_j).starProjection`, `λ_j = sphericalEigenvalue 6 j = j(j+5)`, `c_j = cDegree j = (j-1)(j+8)`.
* `A = firstHarmonic u`, `s = firstHarmonicMass u`, `t = linkEnergy u - 6`, `d = spread x`, `A_* = spreadGain x`, `ξ_i = ⟪ξ, e i⟫` (frame coordinate). `⟪A e_i, A e_j⟫ = s x_i δ_ij` (`hF.inner_firstHarmonic`): the paper's
  `α_i f_i` is `A e_i`. **No target frame `f_i` is needed**, so `α_i = 0` is no special case.
* `ζ = lengthDefect u = 1 - ∑ x_i ξ_i² = ∑ (1 - x_i) ξ_i²` on the sphere; the paper's `ψ` is `s ζ`. As an operator on `𝓛 6`: `T = quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)`.
* `u_j = harmonicPart u j`, its coordinates `y_{j,α} = harmonicProj 6 j (fun ξ => u ξ α)`; `DM j = degreeMass u j = ∑_α ‖y_{j,α}‖²`, `WM j = weightedMass u j = ∑_α ⟪T y_{j,α}, y_{j,α}⟫`, `WP j = weightedPair u j = ∑_α ⟪T y_{j,α}, y_{j+2,α}⟫`.
  For `j ≠ 1`: `q_j = DM j / t`, `M_j = WM j / t`, `N_j = WP j / t`. At `j = 1` the structure `sixHarmonics` stores `0`, but `DM 1, WM 1, WP 1` are the true values (they are needed below).
* `K = ∫ |∇u|² ζ`, so `(sixHarmonics u x).kE = K / t`. The paper's `P_3` is `9 WP 1 / t`; `.44 P_3 = 3.96 WP 1 / t`.
* The paper's `z_ij` occurs only through `Y_ij = cubicEntry u e i j = ∫ ξ_i ξ_j² ⟪u_3, A e_i⟫` (`= α_i z_ij`).
* `C_3 = 11.7 (6/13 q_3 - M_3)`.
* `z = t/s`, `w = (1-s)/s`, `m = d/z = d s/t`; the paper's `x` of line 1350 is `w/z`.

## 2. The argument

**(I) Spectral identities (replaces (E.S), (E.S1)).** For smooth `f, g`: `⟪T f, g⟫ = ∑_j (⟪T f_j, g_j⟫ + ⟪T f_j, g_{j+2}⟫ + ⟪T f_{j+2}, g_j⟫)` because `T` connects only `j` with `j, j±2`. Let `Lf = -Δ(homExt f)` on the sphere,
`e = |∇u|²`, `w_α = e u_α = L u_α` (harmonic map equation), `w'_α = L w_α`; then `Π_j w = λ_j u_j`, `Π_j w' = λ_j² u_j`. Apply this to `(u,u)`, `(u,w)`, and to `(u,w')` minus `(w,w)`, and sum over `α`:
 * (S1) `∑ (WM_j + 2 WP_j) = ∫ ζ |u|² = ∫ ζ = 0`;
 * (S2) `∑ (λ_j WM_j + (λ_j + λ_{j+2}) WP_j) = ∫ ζ e |u|² = K`;
 * (S3) `∑ (λ_{j+2} - λ_j)² WP_j = ∫ ζ (u·w' - |w|²) = ∫ ζ (-Δe) = 14 K`, since `u·Δ(eu) = Δe - e²` on the sphere (`u·∂u = 0`) and `ζ ∈ H_2`, `λ_2 = 14`.
 Here `λ_j + λ_{j+2} = 2c_j + 30`, `(λ_{j+2} - λ_j)² = 16 c_j + 324`. **Termwise** linear combinations:
 * (Ra) `∑_j (.4 λ_j + 2.1) WM_j = -.3 K`  [`(8·S2 - S3 + 42·S1)/20`];
 * (Rb) `∑_j [13 (λ_j - 24) WM_j + 18 (c_j - 22) WP_j] = 6 K`  [`13·S2 - ½·S3 - 312·S1`].
 The sums run over ALL `j ≥ 0`, including 1. The `j = 1` terms give `m` and `P_3`: `WM 1 = -(2/9) s d`. So neither `P_3`, `Ψ` nor `D_A` is needed.

**(II) (E.TC) without the inversion of the rank-one form.** Ladder identity at degree 3 (II.B.1, Q5+Q6): `6/13 DM 3 - WM 3 = (22/13) ∑_i x_i ∑_α ‖P_2(ξ_i y_{3,α})‖²`, so `t C_3 = 19.8 ∑_i x_i ∑_α ‖P_2(ξ_i y_{3,α})‖²`.
For a test `g_i : S⁶ → ℝ^{k+1}` with coordinates in `H_2`: `‖P_2(ξ_i y)‖² ≥ 2⟪ξ_i y, g_i⟫ - ‖g_i‖²`. Take, for a real matrix `B` with zero diagonal and `δ ∈ ℝ⁷`,
`g_i(ξ) = [δ_i (ξ_i² - 1/7) + ∑_j B_ij (ξ_j² - 1/7)] A e_i + 2 ξ_i ∑_a B_ai ξ_a A e_a`.
Only **fourth** moments are needed. With `∑_j Y_ij = 0` (`∑ ξ_j² = 1`, `H_1 ⊥ H_3`):
`∑_i x_i ∑_α ‖P_2(ξ_i y_α)‖² ≥ 2 [∑_ij (x_i + 2x_j) B_ij Y_ij + ∑_i x_i δ_i Y_ii] - (2s/63) [∑_ij x_i (x_i + 2x_j) B_ij² + ∑_i x_i² δ_i²]`.   (TR)
Choose `δ_i = -l/10`, `B_ij = [(x_i - x_j) F_ij - l x_i] / (10 (x_i + 2x_j))` for `i ≠ j` (0/0 = 0 is correct: then `x_i = x_j = 0`). For **every** real matrix `F` and every real `l`:
`t C_3 ≥ 3.96 ∑_ij (x_i - x_j) F_ij Y_ij - (.396/63) s · rowCost x F l`,                                                  (SC)
`rowCost x F l = (2/3) l² ∑ x_i² + ∑_ij x_i ((x_i - x_j) F_ij - l x_i)² / (x_i + 2x_j)` (sum over all pairs, diagonal included).
Use 1: `F = 1`, `l = A_*`. Then `∑_ij (x_i - x_j) Y_ij = WP 1`, and **exactly** `rowCost x 1 A_* = 49 d [(1 - A_*) - (3 - 2A_*)²/3 · H_*]`, `H_* = pairAverage x (ab/((a+2b)(b+2a)))`. As `.396·49/63 = .308`, this is (E.TC).
Use 2 (II.D, (E.JW)): `F_ij = 1 - M' x_j b_j f_ij` with the same `l = A_*`, see §3.7. The paper's inversion, its Cauchy step and `A'U² ≥ 2A_*U - A_*²/A'` all disappear: they are the statement "`l = A_*` is an admissible choice".

**(III) Odd tail without planar vectors.** `R = quadraticOp m (fun i => x_0 - x_i)` (multiplication by `X - φ² ≥ 0`) is symmetric and `⟪Rφ,φ⟫ = ∑ (x_0 - x_i)‖ξ_i φ‖² ≥ 0`; `⟪R v_i, v_j⟫ = 0` for `v_i = y_{2i+5,α}`, `|i-j| ≥ 2`.
Abstract lemma: if `κ_i² ≤ p_i p_{i+1}`, `p_i > 0`, then `∑_{i≤n} p_i⟪Rv_i,v_i⟫ + 2∑_{i<n} κ_i⟪Rv_i,v_{i+1}⟫ ≥ p_n ⟪R S_n, S_n⟫ ≥ 0` for `S_0 = v_0`, `S_{i+1} = v_{i+1} + (κ_i/p_{i+1}) S_i`. With `p_i = λ_j - 24 = (j-3)(j+8)`,
`κ_i = (9/13)(c_j - 22) = (9/13)(j-3)(j+10)`, `j = 2i+5`, and `n → ∞`: `∑_{odd j≥5} [13 (λ_j-24) WM_j + 18 (c_j-22) WP_j] ≥ -13 (x_0 - 1) ∑_{odd j≥5} (λ_j - 24) DM_j`.

**(IV) Collection.** Write sums as (even) + (j=1) + (j=3) + (odd ≥ 5). In `t`-units, `k_e = K/t`:
 (Ra): `m - .3k_e = ∑_even (.4λ+2.1) M + 11.7 M_3 + ∑_{odd≥5}`; by (E.Q) `(.4λ_j+2.1) M_j ≤ .2j(2j+3) q_j ≤ [.3(λ_j-6) + .1(λ_j-24)] q_j` for `j ≥ 3`; `∑ (λ_j-6) q_j = 1` over all `j`, its `j = 1` term is 0, its `j = 3` term is `18 q_3`. So
 `m - .3k_e ≤ ∑_even (.4λ+2.1)M - C_3 + .3 - .3∑_even(λ-6)q + .1 r_o`.
 (Rb)/100: `3.96 WP_1/t = ∑_even [.13(λ-24)M + .18(c-22)N] + (odd≥5) + .52 m - .06 k_e` (the `j = 3` coefficients `λ_3 - 24`, `c_3 - 22` vanish), and (III).
 Add: `1.52 m - .36 k_e - .3 - (.10 + .13(X-1)) r_o + ∑_even[…] + (C_3 - 3.96 WP_1/t) ≤ 0`.                                    (CORE)
 With `k_e = 1 + m/s - δ_φ`, `1/s = 1 + w`, `m w = d w/z`, `d = z m`: `1.52 m - .36 k_e - .3 = -.66 + (1.16 - .02z) m + .02 d (1 - 18 w/z) + .36 δ_φ`. Finally (E.TC): `C_3 - 3.96 WP_1/t ≥ -.308 (1-A_*) m + .308 m (3-2A_*)² H_*/3`. Done (`1.16 - .308 = .852`).

**Summability.** Never by estimates on derivatives. `∑ DM_j`, `∑ λ_j DM_j` from `sphere_l2_parseval`, `sphere_dirichlet_parseval`. For the weighted sums: `|⟪T φ_j, ψ_{j+m}⟫| ≤ (‖T‖/2)(‖φ_j‖² + ‖ψ_{j+m}‖²)` with `φ, ψ ∈ {u_α, w_α, w'_α}` (A1), each family being
square summable by Parseval; this already contains the weights `λ_j`, `λ_j²`, because `λ_j u_j = Π_j w`. The even and odd parts are `Summable.comp_injective` of these.

## 3. Lemmas

Total 35 lemmas, about 1,850 lines. New files (add them to `HarmonicMap.lean`):

| file | group | lemmas | lines | needs |
|---|---|---|---|---|
| `HarmonicMap/Defs/CubicCoupling.lean` | – | 2 definitions | 35 | – |
| `HarmonicMap/Analysis/BandOperator.lean` | A | A1–A9 | 430 | – (Mathlib only) |
| `HarmonicMap/SixSphere/ThirdHarmonicScalar.lean` | R | R1–R5 | 290 | Defs |
| `HarmonicMap/Sphere/QuadraticClasses.lean` | S | S1 | 90 | – |
| `HarmonicMap/SixSphere/SpectralIdentities.lean` | C | C1–C10 | 500 | A1–A5, S1, II.B.1 |
| `HarmonicMap/SixSphere/CubicCoupling.lean` | D | D1–D8 | 390 | A9, R2, R4, S1, C9, II.B.1 |
| `HarmonicMap/SixSphere/ThirdHarmonic.lean` | E | E1, target | 130 | all |

Groups A, R, S are mutually independent and do not need II.B.1: write them in parallel. C and D are independent of each other except D6 → C9. All files: `module`, `public import …`, `@[expose] public section`, `namespace HarmonicMap`,
`open MeasureTheory Metric`, `open scoped ContDiff Laplacian RealInnerProductSpace`, and
`local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))`, `local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))`. In C, D, E: `variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}`.

### 3.0 Used from II.B.1 (names of `plans/II.B.1.md`)
`quadraticOp m c = ∑ i, c i • (m i ∘L m i)`; `inner_starProjection_of_mem (hr : r ∈ K) w : ⟪r, K.starProjection w⟫ = ⟪r, w⟫`; `inner_quadraticOp hm c φ ψ : ⟪quadraticOp m c φ, ψ⟫ = ∑ i, c i * ⟪m i φ, m i ψ⟫`; `quadraticOp_symm`;
`sum_normSq_map` (`∑‖m i φ‖² = ‖φ‖²`); `sum_normSq_step` (`(2l+d+1) ∑‖P_l m_iφ‖² = (l+1)‖φ‖²`); `inner_quadraticOp_self` (`(2l+d+3)⟪Tφ,φ⟫ = (∑c)‖φ‖² + (4l+2d+2)∑c_i‖P_l m_iφ‖²`);
`HarmonicLadder.inner_map_map_eq_zero` (`⟪n φ, n ψ⟫ = 0` for `φ ∈ H i, ψ ∈ H j`, `i ≠ j, i ≠ j+2, j ≠ i+2`); `coeFn_quadraticOp e c φ`; `sum_sphereMul_basis e φ : ∑ i, sphereMul d (e i) (sphereMul d (e i) φ) = φ`;
`lengthDefect_eq hF hs (hξ : ‖ξ‖ = 1) : lengthDefect u ξ = ∑ i, (1 - x i) * ⟪ξ, e i⟫^2`; `frame_weights hF hs : (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ x 0) ∧ ∑ i, x i = 7`;
`integral_lengthDefect_inner hF hs i j : ∫ lengthDefect u ξ * ⟪harmonicPart u i ξ, harmonicPart u j ξ⟫ = ∑ α, ⟪quadraticOp … (harmonicProj 6 i …), harmonicProj 6 j …⟫`; G4 (`degreeMass u j = ∑ α, ‖harmonicProj 6 j _‖^2`); the second claim of `degree_coupling` (`M_j ≤ 2j q_j/(2j+7)`).
`hm := fun i => sphere_harmonicLadder (e.norm_eq_one i)` ✔. If II.B.1 is late, only these small lemmas are needed, not its target.

### 3.1 Definitions (`Defs/CubicCoupling.lean`, import `HarmonicMap.Defs.SixSphereHarmonics`). File name must not match `Defs/SixSphere*.lean` (frozen glob).
```lean
/-- `Y_ij = ∫ ξ_i ξ_j² ⟨u₃, A e_i⟩`, the paper's `α_i z_ij` (`main.tex` line 3066). -/
noncomputable def cubicEntry {k : ℕ} (u : (𝔼 6) → 𝔼 k) (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (i j : Fin 7) : ℝ :=
  ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫ ∂(sphereMeasure (𝔼 6))
/-- The cost of the square completion in (E.TC) with row multipliers `F` and parameter `l`. -/
noncomputable def rowCost (x : Fin 7 → ℝ) (F : Fin 7 → Fin 7 → ℝ) (l : ℝ) : ℝ :=
  2 / 3 * l ^ 2 * ∑ i, x i ^ 2 + ∑ i, ∑ j, x i * ((x i - x j) * F i j - l * x i) ^ 2 / (x i + 2 * x j)
```

### 3.2 Group A (abstract). `variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection]`
Standing hypothesis `hP : ∀ Φ Ψ : 𝓗, HasSum (fun j => ⟪(H j).starProjection Φ, (H j).starProjection Ψ⟫) ⟪Φ, Ψ⟫` (for the sphere: `hasSum_inner_starProjection` ✔ in `Sphere/CurrentOperator.lean`).

**A1** (40) `theorem summable_inner_band (hP …) (T : 𝓗 →L[ℝ] 𝓗) (m : ℕ) (Φ Ψ : 𝓗) : Summable fun j => ⟪T ((H j).starProjection Φ), (H (j + m)).starProjection Ψ⟫`
 `hΦ : Summable fun j => ‖(H j).starProjection Φ‖^2` from `(hP Φ Φ).summable`, `real_inner_self_eq_norm_sq`; the same for `Ψ`, shifted by `(summable_nat_add_iff m).mpr`. `Summable.of_norm_bounded` ✔ with bound `‖T‖/2 * (‖P_jΦ‖^2 + ‖P_{j+m}Ψ‖^2)`:
 `abs_real_inner_le_norm`, `T.le_opNorm`, then `nlinarith [sq_nonneg (a - b), norm_nonneg T]` with `a = ‖P_jΦ‖`, `b = ‖P_{j+m}Ψ‖`.

**A2** (80)
```lean
theorem hasSum_inner_band (hP …) {T : 𝓗 →L[ℝ] 𝓗} (hT : ∀ φ ψ, ⟪T φ, ψ⟫ = ⟪φ, T ψ⟫)
    (hband : ∀ i j, i ≠ j → i ≠ j + 2 → j ≠ i + 2 → ∀ φ ∈ H i, ∀ ψ ∈ H j, ⟪T φ, ψ⟫ = 0) (Φ Ψ : 𝓗) :
    HasSum (fun j => ⟪T ((H j).starProjection Φ), (H j).starProjection Ψ⟫ + ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Ψ⟫
        + ⟪T ((H (j + 2)).starProjection Φ), (H j).starProjection Ψ⟫) ⟪T Φ, Ψ⟫
```
 Let `β i j := ⟪T (P_i Φ), P_j Ψ⟫`. (1) Fix `j`, `ψ = P_jΨ ∈ H j`. `hP Φ (T ψ)`: its terms are `⟪P_iΦ, P_i(Tψ)⟫ = ⟪P_iΦ, Tψ⟫ = β i j` (`inner_starProjection_of_mem`, `hT`), and `β i j = 0` unless `i = j`, `i = j+2` or `j = i+2`.
 (2) So `⟪TΦ, ψ⟫ = ⟪Φ, Tψ⟫ = β j j + β (j+2) j + g j`, `g j := if 2 ≤ j then β (j-2) j else 0`: `HasSum.unique` with `hasSum_sum_of_ne_finset_zero` ✔; do `rcases j with _ | _ | j` (finite sets `{0,2}`, `{1,3}`, `{j, j+2, j+2+2}`), side goals `omega`.
 (3) `hP (T Φ) Ψ`: terms `⟪P_j(TΦ), P_jΨ⟫ = ⟪TΦ, P_jΨ⟫` (use `Submodule.inner_starProjection_left_eq_right` ✔). (4) `∑ g`: `(hasSum_nat_add_iff 2).mp` ✔ applied to `fun j => g (j+2) = β j (j+2)` and `g 0 = g 1 = 0`. (5) Add the three sums, which are summable by A1
 (`β (j+2) j = ⟪T (P_jΨ), P_{j+2}Φ⟫` by `hT`, `real_inner_comm`), and use `HasSum.unique`/`HasSum.add`.

**A3** (55) → A1, A2
```lean
theorem band_spectral_identities (hP …) {T} (hT …) (hband …) {l : ℕ → ℝ} {Φ W W' : 𝓗}
    (hW : ∀ j, (H j).starProjection W = l j • (H j).starProjection Φ) (hW' : ∀ j, (H j).starProjection W' = l j ^ 2 • (H j).starProjection Φ) :
    Summable (fun j => ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫) ∧
    Summable (fun j => l j * ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫) ∧
    HasSum (fun j => ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫ + 2 * ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫) ⟪T Φ, Φ⟫ ∧
    HasSum (fun j => l j * ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫
      + (l j + l (j + 2)) * ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫) ⟪T Φ, W⟫ ∧
    HasSum (fun j => (l (j + 2) - l j) ^ 2 * ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫) (⟪T Φ, W'⟫ - ⟪T W, W⟫)
```
 A1 with `(Φ,Φ)`, `(Φ,W)`; A2 with `(Φ,Φ)`, `(Φ,W)`, and `(Φ,W')` minus `(W,W)` (`HasSum.sub`). Rewrite by `hW, hW', map_smul, real_inner_smul_left, real_inner_smul_right`; `⟪T P_{j+2}Φ, P_jΦ⟫ = ⟪T P_jΦ, P_{j+2}Φ⟫`; `HasSum.congr_fun`/`funext j; ring`.
 Third: `(l_j² a + (l_{j+2}² + l_j²) b) - (l_j² a + 2 l_j l_{j+2} b)`.

**A4** (50)
```lean
theorem tridiagonal_nonneg {R : 𝓗 →L[ℝ] 𝓗} (hR : ∀ φ ψ, ⟪R φ, ψ⟫ = ⟪φ, R ψ⟫) (h0 : ∀ φ, 0 ≤ ⟪R φ, φ⟫) {v : ℕ → 𝓗}
    (hv : ∀ i j, i + 2 ≤ j → ⟪R (v i), v j⟫ = 0) {p κ : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hκ : ∀ i, κ i ^ 2 ≤ p i * p (i + 1)) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), p i * ⟪R (v i), v i⟫ + 2 * ∑ i ∈ Finset.range n, κ i * ⟪R (v i), v (i + 1)⟫
```
 Prove by induction on `n`: `∃ S, (∀ j, n + 1 ≤ j → ⟪R S, v j⟫ = ⟪R (v n), v j⟫) ∧ p n * ⟪R S, S⟫ ≤ (the sum)`. `n = 0`: `S = v 0`. Step: `S' = v (n+1) + (κ n / p (n+1)) • S`. For `j ≥ n+2`: `⟪R S', v j⟫ = ⟪R v_{n+1}, v j⟫ + ρ⟪R v_n, v j⟫` and the last is `0` by `hv`.
 `p' ⟪RS',S'⟫ = p'⟪Rv',v'⟫ + 2κ_n⟪R v_n, v'⟫ + (κ_n²/p')⟪RS,S⟫` (`inner_add_left/right`, `hR`, `real_inner_comm`) and `κ_n²/p' ≤ p_n` (`div_le_iff₀`), times `h0 S`. `Finset.sum_range_succ`. No `H` instance is used (`omit`).

**A5** (20, reals) `theorem tsum_nonneg_of_shifted_sums {f g : ℕ → ℝ} (h : ∀ n, 0 ≤ ∑ i ∈ Finset.range (n + 1), f i + ∑ i ∈ Finset.range n, g i) (hf : Summable f) (hfg : Summable fun i => f i + g i) : 0 ≤ ∑' i, (f i + g i)`
 `Finset.sum_range_succ`; the sequence `∑_{i<n}(f+g) + f n` tends to the `tsum` (`hfg.hasSum.tendsto_sum_nat`, `hf.tendsto_atTop_zero`, `.add`); `ge_of_tendsto'` ✔.

**A6** (10) `theorem two_inner_sub_normSq_le {K : Submodule ℝ 𝓗} [K.HasOrthogonalProjection] {g : 𝓗} (hg : g ∈ K) (z : 𝓗) : 2 * ⟪z, g⟫ - ‖g‖ ^ 2 ≤ ‖K.starProjection z‖ ^ 2`
 `⟪z, g⟫ = ⟪K.starProjection z, g⟫`; `norm_sub_sq_real (K.starProjection z) g ≥ 0`.

**A7** (45) → A6
```lean
theorem sum_normSq_starProjection_ge {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection] (z : ι → 𝓗)
    {v : κ → EuclideanSpace ℝ ι} {c : κ → ℝ} (hv : ∀ a b, ⟪v a, v b⟫ = if a = b then c a else 0) {w : κ → 𝓗} (hw : ∀ a, w a ∈ K) :
    2 * ∑ a, ⟪∑ α, v a α • z α, w a⟫ - ∑ a, c a * ‖w a‖ ^ 2 ≤ ∑ α, ‖K.starProjection (z α)‖ ^ 2
```
 A6 for each `α` with `g_α = ∑ a, v a α • w a` (`Submodule.sum_mem`, `smul_mem`); sum over `α`. `∑_α⟪z_α, g_α⟫ = ∑_a⟪∑_α v_aα z_α, w_a⟫` (`inner_sum, sum_inner, real_inner_smul_*, Finset.sum_comm`).
 `∑_α‖g_α‖² = ∑_a∑_b (∑_α v_aα v_bα)⟪w_a,w_b⟫`, and `∑_α v_aα v_bα = ⟪v a, v b⟫` (`PiLp.inner_apply`; watch the order of the factors); `Finset.sum_ite_eq`.

**A8** (20) `theorem normSq_sum_gram_le {β : Fin 7 → 𝓗} (h : ∀ i j, ⟪β i, β j⟫ = (if i = j then 2 / 63 else 0) - 2 / 441) (c : Fin 7 → ℝ) : ‖∑ j, c j • β j‖ ^ 2 ≤ 2 / 63 * ∑ j, c j ^ 2`
 `‖·‖² = ∑_i∑_j c_i c_j ⟪β i, β j⟫ = (2/63)∑c² - (2/441)(∑c)²`.

**A9** (100) → A7. The test functions, abstractly; the only place where the double sums over `Fin 7` are reorganised.
```lean
theorem cubic_test_abstract {ι : Type*} [Fintype ι] (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection] (m : Fin 7 → 𝓗 →L[ℝ] 𝓗) (y : ι → 𝓗)
    {v : Fin 7 → EuclideanSpace ℝ ι} {x : Fin 7 → ℝ} {s : ℝ} (hs : 0 ≤ s) (hx : ∀ i, 0 ≤ x i) (hv : ∀ i j, ⟪v i, v j⟫ = if i = j then s * x i else 0)
    {β : Fin 7 → Fin 7 → 𝓗} (hβ : ∀ i j, β i j ∈ K) {Y : Fin 7 → Fin 7 → ℝ}
    (h1 : ∀ i j, ⟪m i (∑ α, v i α • y α), β j j⟫ = Y i j) (h2 : ∀ i a, ⟪m i (∑ α, v a α • y α), β i a⟫ = Y a i)
    (hn : ∀ i a, i ≠ a → ‖β i a‖ ^ 2 = 1 / 63) (hd : ∀ c : Fin 7 → ℝ, ‖∑ j, c j • β j j‖ ^ 2 ≤ 2 / 63 * ∑ j, c j ^ 2)
    {B : Fin 7 → Fin 7 → ℝ} (hB : ∀ i, B i i = 0) (δ : Fin 7 → ℝ) :
    2 * ((∑ i, ∑ j, (x i + 2 * x j) * B i j * Y i j) + ∑ i, x i * δ i * Y i i)
        - 2 / 63 * s * ((∑ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2) + ∑ i, x i ^ 2 * δ i ^ 2)
      ≤ ∑ i, x i * ∑ α, ‖K.starProjection (m i (y α))‖ ^ 2
```
 Fix `i`. A7 with `z α = m i (y α)`, `c a = s * x a`, `w a = (2 * B a i) • β i a + (if a = i then ∑ j, (B i j + if j = i then δ i else 0) • β j j else 0)`. `∑ α, v a α • m i (y α) = m i (∑ α, v a α • y α)` (`map_sum, map_smul`).
 Linear part: `∑_a ⟪…, w a⟫ = 2∑_a B a i * Y a i + ∑_j B i j * Y i j + δ i * Y i i` (`h2` for the first summand, `h1` with `a = i` for the second).
 Norms: `a ≠ i`: `‖w a‖² = 4 (B a i)²/63`; `a = i`: `B i i = 0`, `‖w i‖² ≤ 2/63 (∑_j (B i j)² + (δ i)²)` (`(B i j + δ·1_{j=i})² = (B i j)² + δ²·1_{j=i}` because `B i i = 0`). So for each `i`
 `2(2∑_a B_ai Y_ai + ∑_j B_ij Y_ij + δ_i Y_ii) - (2s/63)(2∑_a x_a B_ai² + x_i ∑_j B_ij² + x_i δ_i²) ≤ ∑_α‖K.starProjection (m i (y α))‖²`: state this as `have hrow`. Multiply by `x i ≥ 0`, sum, and use
 `∑_i∑_a x_i B_ai Y_ai = ∑_i∑_j x_j B_ij Y_ij`, `∑_i∑_a x_i x_a B_ai² = ∑_i∑_j x_i x_j B_ij²` (`Finset.sum_comm`); finish with `Finset.mul_sum, Finset.sum_add_distrib`, `ring_nf`/`linarith`. If it exceeds 120 lines, make `hrow` a separate lemma.

### 3.3 Group R (real numbers; imports `Defs.CubicCoupling`, `Defs.SixSphereComparison`)

**R1** (30) For `a b ≥ 0`, with `h = a*b/((a+2*b)*(b+2*a))`:
```lean
theorem rowCost_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℝ) :
    a * ((a - b) * 1 - l * a) ^ 2 / (a + 2 * b) + b * ((b - a) * 1 - l * b) ^ 2 / (b + 2 * a)
      = (a - b) ^ 2 * ((1 - 2 * l + 2 / 3 * l ^ 2) - (3 - 4 * l + 4 / 3 * l ^ 2) * (a * b / ((a + 2 * b) * (b + 2 * a)))) + l ^ 2 * (a ^ 2 + b ^ 2) / 3
```
 `rcases` on `a + 2*b = 0` (then `a = b = 0`, `simp`); otherwise `a+2b > 0` and `b+2a > 0`; `field_simp; ring`.

**R2** (70) → R1
```lean
theorem rowCost_one {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (h7 : ∑ i, x i = 7) :
    rowCost x (fun _ _ => 1) (spreadGain x)
      = 49 * spread x * ((1 - spreadGain x) - (3 - 2 * spreadGain x) ^ 2 / 3 * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
```
 `G i j` = summand. `2∑∑G = ∑∑(G i j + G j i)` (`Finset.sum_comm`), R1. `∑ x_i² = 7 + 7 spread x`; `∑_i∑_j (x_i-x_j)² = 98 spread x`; `∑_i∑_j (x_i² + x_j²) = 14 ∑ x_i²`;
 `K₂ := ∑_i∑_j (x_i-x_j)² h_ij = 2 * (49 * spread x * pairAverage x h)`: `Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag` ✔ (additive form of `prod_prod_Ioi_mul_eq_prod_prod_off_diag`, `Algebra/Order/BigOperators/Group/LocallyFinite.lean`), the diagonal is 0 (`Finset.sum_compl…`/`Finset.sum_erase`-type step:
 `∑ j ∈ {i}ᶜ, f j i = ∑ j, f j i` as `f i i = 0`, `Finset.sum_subset`), and `(49 d)·(y/(49 d)·h) = y·h` if `d ≠ 0`; if `d = 0` all `x_i = 1` (`Finset.sum_eq_zero_iff_of_nonneg`), so both sides are 0. Then with `l = spreadGain x`:
 `rowCost = 49d(1-2l+(2/3)l²) - (3-4l+(4/3)l²)·49d·H + 21 l²(1+d)`, and `l (9+23d) = 21 d` (`div_mul_cancel₀`, `9+23d > 0`): `linear_combination` with coefficient `(7/3)·l` on that identity (`49dl²·(2/3)+21l²+21l²d = (7/3)l·l(9+23d) = 49dl`).

**R3** (20) for II.D only
```lean
theorem rowCost_one_sub (x : Fin 7 → ℝ) (φ : Fin 7 → Fin 7 → ℝ) (l : ℝ) :
    rowCost x (fun i j => 1 - φ i j) l = rowCost x (fun _ _ => 1) l
      - 2 * ∑ i, ∑ j, φ i j * (x i * (x i - x j) * ((1 - l) * x i - x j) / (x i + 2 * x j)) + ∑ i, ∑ j, φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j))
```
 No sign hypothesis: termwise `ring` (division is multiplication by the inverse), then `Finset.sum_add_distrib`, `Finset.mul_sum`.

**R4** (55) the choice of `B, δ`
```lean
theorem exists_row_choice {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) {Y : Fin 7 → Fin 7 → ℝ} (hY : ∀ i, ∑ j, Y i j = 0) (F : Fin 7 → Fin 7 → ℝ) (l : ℝ) :
    ∃ (B : Fin 7 → Fin 7 → ℝ) (δ : Fin 7 → ℝ), (∀ i, B i i = 0) ∧
      (∑ i, ∑ j, (x i + 2 * x j) * B i j * Y i j) + ∑ i, x i * δ i * Y i i = 1 / 10 * ∑ i, ∑ j, (x i - x j) * F i j * Y i j ∧
      (∑ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2) + ∑ i, x i ^ 2 * δ i ^ 2 = 1 / 100 * rowCost x F l
```
 `B i j = if i = j then 0 else ((x i - x j) * F i j - l * x i) / (10 * (x i + 2 * x j))`, `δ i = -l/10`. Termwise (cases `i = j`; `x i + 2 x j = 0`, then `x i = x j = 0`; else `field_simp`):
 `(x_i+2x_j) B_ij Y_ij = 1/10 ((x_i-x_j)F_ij - l x_i) Y_ij + (if i = j then l/10 * x_i * Y_ii else 0)`; the `l x_i` terms cancel by `hY`.
 `x_i (x_i+2x_j) B_ij² = 1/100 · x_i ((x_i-x_j)F_ij - l x_i)²/(x_i+2x_j) - (if i = j then l²x_i²/300 else 0)`.

**R5** (110) collection (IV), sequences only
```lean
theorem third_harmonic_scalar {q M N : ℕ → ℝ} {m k X : ℝ} (hqs : Summable q)
    (hq : HasSum (fun j => (sphericalEigenvalue 6 j - 6) * q j) 1)
    (ha : HasSum (fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * M j) (-(0.3 * k)))
    (hb : HasSum (fun j => 13 * ((sphericalEigenvalue 6 j - 24) * M j) + 18 * ((cDegree j - 22) * N j)) (6 * k))
    (hM : M 1 = -(2 / 9 * m))
    (hQ : ∀ i : ℕ, M (2 * i + 5) ≤ 2 * ((2 * i + 5 : ℕ) : ℝ) / (2 * ((2 * i + 5 : ℕ) : ℝ) + 7) * q (2 * i + 5)) (hq0 : ∀ j, 0 ≤ q j)
    (hT : -(13 * (X - 1) * ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * q (2 * i + 5))
      ≤ ∑' i : ℕ, (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * M (2 * i + 5)) + 18 * ((cDegree (2 * i + 5) - 22) * N (2 * i + 5)))) :
    1.52 * m - 0.36 * k - 0.3 - (0.10 + 0.13 * (X - 1)) * (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * q (2 * i + 5))
      + (∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * q (2 * i)
          + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * M (2 * i) + 0.18 * (cDegree (2 * i) - 22) * N (2 * i)))
      + (11.7 * (6 / 13 * q 3 - M 3) - 3.96 * N 1) ≤ 0
```
 First a helper (15 lines): `tsum_split {f : ℕ → ℝ} (hf : Summable f) : ∑' j, f j = (∑' i, f (2 * i)) + (f 1 + f 3 + ∑' i, f (2 * i + 5))` from `tsum_even_add_odd` ✔ and `Summable.sum_add_tsum_nat_add 2` ✔ (`2*(i+2)+1 = 2*i+5`: `congr 1; ring`/`omega`);
 summability of the parts by `hf.comp_injective` ✔ (`fun i j h => by omega` after `simp`).
 Atoms: `E1 = ∑'(λ-6)q(2i)`, `O1 = ∑'(λ-6)q(2i+5)`, `ro = ∑'(λ-24)q(2i+5)`, `Ea, Oa` (sequence of `ha`), `Eb, Ob` (sequence of `hb`). Facts: `E1 + 0 + 18*q 3 + O1 = 1`; `Ea + 4.5*M 1 + 11.7*M 3 + Oa = -0.3k`;
 `Eb + (13*(-18)*M 1 + 18*(-22)*N 1) + 0 + Ob = 6k` (evaluate `sphericalEigenvalue 6 1 = 6`, `… 3 = 24`, `cDegree 1 = 0`, `cDegree 3 = 22` by `norm_num [sphericalEigenvalue, cDegree]`);
 `Oa ≤ 0.3*O1 + 0.1*ro`: `Summable.tsum_le_tsum` with, for `j = 2i+5`, `(.4λ+2.1)·2j/(2j+7) = .2j(2j+3) ≤ .3(λ-6)+.1(λ-24)` (difference `1.4j - 4.2 ≥ 0`), times `q j ≥ 0`, and `.4λ+2.1 ≥ 0` times `hQ`.
 The even sum of the claim is `0.3*E1 + 0.01*Eb - Ea` (`← tsum_mul_left`, `← Summable.tsum_add`, `tsum_congr`, `ring`). Then `linarith` with the products `X * ro` as one atom (`nlinarith` not needed: expand `(0.10+0.13*(X-1))*ro` by `ring_nf` first or set `P := (X-1)*ro`).

### 3.4 Group S (`Sphere/QuadraticClasses.lean`; imports `Sphere.Ladder`, `Sphere.QuadraticMoment`, `Analysis.BandOperator`)
**S1** (85) → A8
```lean
theorem exists_quadratic_classes (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) :
    ∃ β : Fin 7 → Fin 7 → 𝓛 6, (∀ i j, β i j ∈ sphericalHarmonic 6 2) ∧
      (∀ i j, β i j =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ - if i = j then 1 / 7 else 0) ∧
      (∀ i j, i ≠ j → ‖β i j‖ ^ 2 = 1 / 63) ∧ ∀ c : Fin 7 → ℝ, ‖∑ j, c j • β j j‖ ^ 2 ≤ 2 / 63 * ∑ j, c j ^ 2
```
 For fixed `i, j`: `ℓ ∈ H_1`, `ℓ =ᵐ ⟪ξ, e j⟫` (`exists_linear_mem` ✔); `sphereMul_mem_of_succ (e.norm_eq_one i) 0` ✔ gives `sphereMul 6 (e i) ℓ = p + r`, `p ∈ H_2`, `r ∈ H_0`; `r` is a.e. a constant `c` (`exists_harmonicPoly_of_mem` ✔, `evalPoly_homogeneous_zero_const` ✔).
 `c = ⟪1, r⟫ = ⟪1, p + r⟫ = ∫ ξ_iξ_j = δ_ij/7`, where `1 ∈ H_0` is the class of the polynomial `1` (`exists_mem_of_harmonicPoly (MvPolynomial.isHomogeneous_one _ _) (by simp)` ✔), `⟪1, p⟫ = 0` (`HarmonicLadder.orthogonal`), `sphere_inner_moment` ✔, `e.inner_eq_ite` ✔. Take `β i j = p`; `choose`.
 Norms by `inner_eq_integral_of_aeeq` ✔: `i ≠ j`: `∫ (ξ_iξ_j)² = 1/63` by `sphere_inner_sq_mul_inner_sq` ✔ (`d = 6`: `7·9·∫ ⟪ξ,e⟫²⟪ξ,a⟫² = ‖a‖² + 2⟪a,e⟫²`). Gram: `∫ (ξ_i²-1/7)(ξ_j²-1/7) = (1+2δ_ij)/63 - 1/49`; copy `m1, m2` from `weighted_quadratic_moments` ✔ (`SixSphere/ConformalMass.lean`). Then A8.

### 3.5 Group C (`SixSphere/SpectralIdentities.lean`). Abbreviate `T := quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)`, `en := gradNormSq (homExt u)`, `μ := sphereMeasure (𝔼 6)`.
**C1** (25) `theorem inner_lengthDefect_toLp (hF) (hs) {f g : sphere (0 : 𝔼 6) 1 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : ⟪T (hf.toLp f), hg.toLp g⟫ = ∫ ξ, lengthDefect u ξ * (f ξ * g ξ) ∂μ`
 `inner_eq_integral_of_aeeq` with `coeFn_quadraticOp` + `hf.coeFn_toLp`; pointwise `lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2)`.

**C2** (30) `theorem harmonicProj_neg_laplacian {d : ℕ} (j : ℕ) {g : (𝔼 d) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) : harmonicProj d j (fun ξ => -Δ (homExt g) (ξ : 𝔼 d)) = sphericalEigenvalue d j • harmonicProj d j (fun ξ => g ξ)`
 `hh, hg2 : MemLp` exactly as in the first lines of the proof of `sphere_dirichlet_parseval` ✔ (`Sphere/Parseval.lean` 682–694); `harmonicProj` unfolds with `dite_eq_left`; `congrArg Subtype.val (sphere_dirichlet_eigencomponent d j g hg hh hg2)` ✔ (`(K.orthogonalProjectionOnto x : 𝓗) = K.starProjection x` is `rfl`). Also export `memLp_neg_laplacian`.

**C3** (35) for `ξ ∈ sphere (0 : 𝔼 6) 1`:
 `theorem sum_mul_laplacian_energy (hu) (hharm) (hξ) : ∑ α, u ξ α * Δ (homExt fun ζ => en ζ * u ζ α) ξ = Δ (homExt en) ξ - en ξ ^ 2`
 Vector form first: `homExt (fun ζ => en ζ • u ζ) = fun y => homExt en y • homExt u y` is `rfl`; `laplacian_fun_smul` ✔ gives `Δ(…) ξ = en ξ • Δ(homExt u) ξ + 2 • fderiv ℝ (homExt u) ξ (gradient (homExt en) ξ) + Δ(homExt en) ξ • u ξ`. Pair with `u ξ`: `Δ(homExt u) ξ = -(en ξ) • u ξ` (`hharm ξ hξ`),
 the middle term is `0` by `inner_conformalField_eq_zero hu _ hξ` ✔ (`conformalField u v ξ = fderiv ℝ (homExt u) ξ v` by `rfl`), `‖u ξ‖ = 1`. Coordinates: `ContDiffAt.laplacian_CLM_comp_left` ✔ with `EuclideanSpace.proj α`; `PiLp.inner_apply`.
 Smoothness: `contDiffOn_homExt_of_contDiffOn (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton)` ✔; values on the sphere: `homExt f ξ = f ξ` (`simp only [homExt, hξ1, inv_one, one_smul]`).

**C4** (35) → S1, C2 `theorem integral_lengthDefect_laplacian (hF) (hs) {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) : ∫ ξ, lengthDefect u ξ * -Δ (homExt g) (ξ : 𝔼 6) ∂μ = 14 * ∫ ξ, lengthDefect u ξ * g ξ ∂μ`
 `b := ∑ j, (1 - x j) • β j j ∈ H_2`, `b =ᵐ lengthDefect u` (`lengthDefect_eq`, `∑(1 - x j)/7 = 0`). For any class `G`: `⟪b, G⟫ = ⟪b, P_2 G⟫`. So `∫ζ(-Δg) = ⟪b, P_2(-Δg)⟫ = λ_2⟪b, P_2 g⟫ = 14⟪b, g⟫`. No Green formula, no polynomial.

**C5** (15) `theorem memLp_link_components (hu)`: `MemLp` of `fun ξ => u ξ α`, `fun ξ => en ξ * u ξ α` and of `fun ξ => -Δ (homExt fun ζ => en ζ * u ζ α) ξ`, and `ContDiffOn ℝ ∞ (homExt fun ζ => en ζ * u ζ α) {0}ᶜ` (`memLp_sphere_of_continuousOn_homExt` ✔, `contDiffOn_homExt_CLM_comp` ✔, `ContDiffOn.mul`).

**C6** (110) → A3, C1–C5
```lean
theorem weighted_spectral_identities (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    Summable (weightedMass u) ∧ Summable (fun j => sphericalEigenvalue 6 j * weightedMass u j) ∧
    HasSum (fun j => weightedMass u j + 2 * weightedPair u j) 0 ∧
    HasSum (fun j => sphericalEigenvalue 6 j * weightedMass u j + (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 2)) * weightedPair u j)
      (∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂μ) ∧
    HasSum (fun j => (sphericalEigenvalue 6 (j + 2) - sphericalEigenvalue 6 j) ^ 2 * weightedPair u j) (14 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂μ)
```
 For each `α` apply A3 (as a term) with `H := sphericalHarmonic 6`, `hP := hasSum_inner_starProjection`, `hT := quadraticOp_symm hm _`, `hband`: `inner_quadraticOp`, every term 0 by `HarmonicLadder.inner_map_map_eq_zero`; `Φ, W, W'` = classes of `u_α`, `en u_α`, `-Δ(homExt (en u_α))`, `l = sphericalEigenvalue 6`.
 `P_j` of a class is `harmonicProj` (`(harmonicProj_of_ae_eq h.coeFn_toLp.symm).symm` ✔). `hW`: C2 with `g = u_α` and `-Δ(homExt u_α) ξ = en ξ * u ξ α` on the sphere (`laplacian_homExt_CLM_comp_link u hu hharm (EuclideanSpace.proj α)` ✔; the functions on the subtype are equal, `funext ξ`). `hW'`: C2 with `g = en u_α`, then `hW`, `smul_smul`, `pow_two`.
 Sum over `α`: `hasSum_sum` ✔, `summable_sum`; `∑_α ⟪T y_{j,α}, y_{j,α}⟫ = weightedMass u j` and `∑_α ⟪T y_{j,α}, y_{j+2,α}⟫ = weightedPair u j` from `integral_lengthDefect_inner` (unfold; `real_inner_self_eq_norm_sq`). Values by C1 and `integral_finsetSum` ✔:
 `∑ ∫ζ u_α² = ∫ζ = 0` (`‖u ξ‖ = 1`; `∫ζ = ∑(1-x_i)/7 = 0`), `∑ ∫ζ u_α(en u_α) = ∫ en ζ`, `∑(∫ζ u_α w'_α - ∫ζ (en u_α)²) = ∫ζ(-Δ en + en² - en²)` (C3) `= 14∫ζ en` (C4 with `g = en`). If long, put the three values in a separate lemma (40 lines).

**C7** (35) → C6 (Ra), (Rb):
 `HasSum (fun j => (0.4 * λ_j + 2.1) * weightedMass u j) (-(0.3 * K))` and `HasSum (fun j => 13 * ((λ_j - 24) * weightedMass u j) + 18 * ((cDegree j - 22) * weightedPair u j)) (6 * K)`.
 `((S2.mul_left 8).sub S3 |>.add (S1.mul_left 42)).mul_left (1/20)` and `(S2.mul_left 13).sub (S3.mul_left (1/2)) |>.sub (S1.mul_left 312)`; `convert … using 1` with `funext j; simp only [sphericalEigenvalue, cDegree]; push_cast; ring`.

**C8** (45) `theorem hasSum_degreeMass (hu) (hharm) : HasSum (degreeMass u) 1 ∧ HasSum (fun j => sphericalEigenvalue 6 j * degreeMass u j) (linkEnergy u)`
 `hasSum_sum` over `α` of `sphere_l2_parseval 6 _` ✔ and `sphere_dirichlet_parseval 6 _` ✔ for `fun ξ => u ξ α`. Values: `∑_α∫ u_α² = ∫‖u‖² = 1` (`sphere_integral_normSq_one 6 k u hu` ✔); `∑_α ∫ gradNormSq (homExt u_α) = linkEnergy u` by `rellich_inner_link` ✔ and
 `sum_integral_gradNormSq_mul_inner_sq_orthonormalBasis` ✔ with `b = EuclideanSpace.basisFun _ ℝ` (`⟪b α, y⟫ = y α` by `simp`).

**C9** (30) → II.B.1 `theorem cubicMass_eq (hF) (hs) : 13 * weightedMass u 3 = 6 * degreeMass u 3 - 22 * ∑ i, x i * ∑ α, ‖(sphericalHarmonic 6 2).starProjection (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2`
 For each `α`, `l = 2`, `d = 6`: `inner_quadraticOp_self`: `13⟪Tφ,φ⟫ = 0·‖φ‖² + 22∑(1-x_i)w_i`; `sum_normSq_step`: `11∑w_i = 3‖φ‖²`. Sum over `α`, `Finset.sum_comm`.

**C10** (95) → A4, A5, C6, C7, C8 (Odd tail)
```lean
theorem odd_tail_ge (hu) (hharm) (hF) (hs) :
    -(13 * (x 0 - 1) * ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * degreeMass u (2 * i + 5))
      ≤ ∑' i : ℕ, (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * weightedMass u (2 * i + 5)) + 18 * ((cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5)))
```
 `R := quadraticOp m (fun i => x 0 - x i)`. For all `φ, ψ`: `⟪Rφ,ψ⟫ = (x 0 - 1)⟪φ,ψ⟫ + ⟪Tφ,ψ⟫` (`inner_quadraticOp` twice and `∑⟪m iφ, m iψ⟫ = ⟪φ,ψ⟫` from `(hm i).symm`, `sum_sphereMul_basis`). Positivity: `x i ≤ x 0`.
 A4 for each `α` with `v i = harmonicProj 6 (2*i+5) u_α`, `p i = λ_{2i+5} - 24`, `κ i = 9/13*(cDegree (2*i+5) - 22)`. `p i = (2i+2)(2i+13) > 0`; `κ² ≤ p p'`: after `simp only [sphericalEigenvalue, cDegree]; push_cast`, `nlinarith`/`positivity` on
 `169·(2i+2)(2i+13)(2i+4)(2i+15) - 81·(2i+2)²(2i+15)² = (2i+2)(2i+15)·[169(2i+13)(2i+4) - 81(2i+2)(2i+15)]`, bracket `= 352 i² + 2992 i + 6358`. `hv`: `i+2 ≤ j` gives degrees `2i+5`, `2j+5` at distance `≥ 4` (`omega`).
 Sum over `α` (finite sums), so for every `n`: `0 ≤ ∑_{i≤n} 13p_i((x 0-1)DM + WM) + ∑_{i<n} 18(c-22)WP` (`13·2·9/13 = 18`; `⟪v_i, v_{i+1}⟫ = 0`). `2*(i+1)+5` against `2*i+5+2`: `rfl` or `by ring`. A5; summability: C6, C8, C7 composed with `fun i => 2*i+5` (`Summable.comp_injective`). `tsum_add`, `tsum_mul_left`.

### 3.6 Group D (`SixSphere/CubicCoupling.lean`)
**D1** (45) `theorem harmonicPart_one_ae (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) : harmonicPart u 1 =ᵐ[μ] fun ξ => firstHarmonic u (ξ : 𝔼 6)`
 Per coordinate `α`: `β₁ := harmonicProj 6 1 u_α ∈ H_1` is a.e. `⟪ξ, a⟫` (`exists_harmonicPoly_of_mem`, `evalPoly_homogeneous_one_linear` ✔). For every `c`: `ℓ_c ∈ H_1` (`exists_linear_mem`), `⟪ℓ_c, β₁⟫ = ⟪c, a⟫/7` (`sphere_inner_moment`) and `= ∫⟪ξ,c⟫u_α = (firstHarmonic u c) α/7`
 (`inner_starProjection_of_mem`, `sphere_integral_inner_mul_inner hu c (EuclideanSpace.single α 1)` ✔). So `⟪c, a⟫ = (firstHarmonic u c) α` for all `c`; take `c = ξ`. (`coeff_harmonicProj_one` ✔ is the same for maps `𝔼 d → 𝔼 d`.) `ae_all_iff`.

**D2** (45) for `j`, `b : 𝔼 k`, `η j b := ∑ α, b α • harmonicProj 6 j (fun ξ => u ξ α)`: (a) `η j b ∈ sphericalHarmonic 6 j`; (b) `η j b =ᵐ fun ξ => ⟪harmonicPart u j ξ, b⟫` (`Lp.coeFn_finsetSum`, `Lp.coeFn_smul`, `PiLp.inner_apply`);
 (c) for continuous `c : sphere (0 : 𝔼 6) 1 → ℝ`: `Integrable (fun ξ => c ξ * ⟪harmonicPart u j ξ, b⟫) μ` (`MemLp.integrable_mul` of `c ∈ L²` and `Lp.memLp (η j b)`, `congr`);
 (d) `∫ ⟪ξ, a⟫ * ⟪harmonicPart u 3 ξ, b⟫ = 0` (`= ⟪ℓ_a, η 3 b⟫`, `H_1 ⊥ H_3`).

**D3** (50) → D2, S1. With `β` of S1, `η = η 3`:
 (a) `⟪sphereMul 6 (e i) (η (A e_i)), β j j⟫ = cubicEntry u e i j`; (b) `⟪sphereMul 6 (e i) (η (A e_a)), β i a⟫ = cubicEntry u e a i`; (c) `∑ j, cubicEntry u e i j = 0`.
 (a), (b): `inner_eq_integral_of_aeeq` with `coeFn_sphereMul` ✔: `∫ ξ_i⟪y,b⟫(ξ_pξ_q - δ_pq/7) = ∫ ξ_iξ_pξ_q⟪y,b⟫ - (δ/7)∫ξ_i⟪y,b⟫`, last `= 0` by D2(d). (c): `integral_finsetSum`, `∑ ξ_j² = 1` (`e.sum_sq_norm_inner_left`/`_right` ✔), D2(d).

**D4** (70) → D1, D3
 (a) `theorem weightedMass_one (hu hF hs) : weightedMass u 1 = -(2 / 9 * (firstHarmonicMass u * spread x))`; (b) `theorem weightedPair_one (hu hF hs) : weightedPair u 1 = ∑ i, ∑ j, (x i - x j) * cubicEntry u e i j`.
 On the sphere `firstHarmonic u ξ = ∑ i, ⟪ξ, e i⟫ • firstHarmonic u (e i)` (`e.sum_repr'` ✔), `‖A ξ‖² = s∑x_iξ_i²` (`hF`), `ζ = ∑(1-x_j)ξ_j²`. (a) `∫ζ‖Aξ‖² = s∑_i∑_j (1-x_j)x_i(1+2δ_ij)/63 = (2s/63)∑(1-x_i)x_i = -(2s/63)·7d` (`∑(1-x_i) = 0`, moments as in S1).
 (b) `∑_i∑_j (1-x_j)Y_ij = ∑_i∑_j (x_i-x_j)Y_ij + ∑_i(1-x_i)∑_jY_ij`, last `= 0` by D3(c). (`harmonicPart u (1+2)` is `harmonicPart u 3` by `rfl`.) Two lemmas of 35 lines.

**D5** (35) → A9, S1, D3 `theorem cubic_test_le (hu hF hs) {B : Fin 7 → Fin 7 → ℝ} (hB : ∀ i, B i i = 0) (δ : Fin 7 → ℝ) : 2 * ((∑ i, ∑ j, (x i + 2 * x j) * B i j * cubicEntry u e i j) + ∑ i, x i * δ i * cubicEntry u e i i)
 - 2 / 63 * firstHarmonicMass u * ((∑ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2) + ∑ i, x i ^ 2 * δ i ^ 2) ≤ ∑ i, x i * ∑ α, ‖(sphericalHarmonic 6 2).starProjection (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2`
 A9 as a term: `K := sphericalHarmonic 6 2`, `m i := sphereMul 6 (e i)`, `v i := firstHarmonic u (e i)`, `hv := hF.inner_firstHarmonic`.

**D6** (30) → D5, R4, C9. **The general lemma for II.D.**
```lean
theorem cubic_square_completion (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (F : Fin 7 → Fin 7 → ℝ) (l : ℝ) :
    3.96 * ∑ i, ∑ j, (x i - x j) * F i j * cubicEntry u e i j - 0.396 / 63 * firstHarmonicMass u * rowCost x F l
      ≤ 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3)
```
 `obtain ⟨B, δ, hB, h1, h2⟩ := exists_row_choice …`; `have := cubic_test_le … hB δ; rw [h1, h2] at this`; C9; `linarith` after multiplying by `19.8`.

**D7** (30) → D6, R2, D4(b). (E.TC), raw: `3.96 * weightedPair u 1 - 0.308 * (firstHarmonicMass u * spread x) * ((1 - spreadGain x) - (3 - 2 * spreadGain x) ^ 2 / 3 * pairAverage x _) ≤ 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3)`. `F = fun _ _ => 1`, `l = spreadGain x`.

**D8** (50) for II.D only → S1, D1, D2. `theorem integral_cubic_link (hu hF hs) {i j} (hij : i ≠ j) : ∫ ξ, ⟪ξ, e i⟫ * ⟪ξ, e j⟫ ^ 2 * ⟪u ξ, firstHarmonic u (e i)⟫ ∂μ = cubicEntry u e i j + firstHarmonicMass u * x i / 63`
 `ρ := sphereMul 6 (e j) (β i j)` is a.e. `ξ_iξ_j²` and `ρ = p + q`, `p ∈ H_3`, `q ∈ H_1` (`sphereMul_mem_of_succ … 1`). So `⟪ρ, U_α⟫ = ⟪p, P_3U_α⟫ + ⟪q, P_1U_α⟫ = ⟪ρ, P_3U_α⟫ + ⟪ρ, P_1U_α⟫`; combine with weights `(A e_i)_α`; `u_1 = Aξ` and `∫ξ_i²ξ_j² = 1/63`.

### 3.7 Group E (`SixSphere/ThirdHarmonic.lean`) and what II.3, II.5, II.D use
**E1** (80) → R5, C7, C8, C10, D4(a), `degree_coupling`. **Export this one: II.3's core inequality (§2.1 of PART2_PLAN) and II.D must start from it, not from the target**, because II.D replaces the estimate of `C_3 - .44P_3`.
```lean
theorem third_harmonic_core (hu) (hharm) (hF) (hs) (ht : 6 < linkEnergy u) :
    -0.66 + (1.16 - 0.02 * (sixHarmonics u x).z) * (sixHarmonics u x).m + 0.02 * spread x * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
        - (0.10 + 0.13 * (x 0 - 1)) * (sixHarmonics u x).rOdd + 0.36 * (sixHarmonics u x).deltaPhi
        + (∑' i : ℕ, (… the same even sum as in the target …))
        + (11.7 * (6 / 13 * (sixHarmonics u x).q 3 - (sixHarmonics u x).M 3) - 3.96 * (weightedPair u 1 / (linkEnergy u - 6))) ≤ 0
```
 R5 with `q j = degreeMass u j / t`, `M j = weightedMass u j / t`, `N j = weightedPair u j / t` for **all** `j` (no `if`), `m = firstHarmonicMass u * spread x / t`, `k = K / t`, `X = x 0`. `hq`: C8: `(∑λ_jDM_j - 6∑DM_j)/t = (E - 6)/t = 1`. `hQ`: `(degree_coupling …).2.1 (2*i+5) (by omega)`.
 Bridge: `have hq' : ∀ j, j ≠ 1 → (sixHarmonics u x).q j = degreeMass u j / t := fun j h => by simp [sixHarmonics, h]`, same for `M, N`; rewrite the `tsum`s with `tsum_congr` (`2*i ≠ 1`, `2*i+5 ≠ 1` by `omega`); `(sixHarmonics u x).rOdd`, `.deltaPhi`, `.kE`, `.z`, `.w`, `.m`, `.s` unfold by `rfl`/`show`.
 Scalars: `m = spread x/((t)/s) = s*spread x/t`; the identity `1.52m - .36k - .3 = -.66 + (1.16-.02z)m + .02d(1-18w/z) + .36(1 + m/s - k)` by `field_simp; ring` (`s ≠ 0`, `t ≠ 0`).

**Target** (50) → E1, D7. Divide D7 by `t`: `C_3 - 3.96 WP_1/t ≥ -.308 m (1-A_*) + .308 m (3-2A_*)²/3·H_*`; `linarith` after `set H := pairAverage x _`, `set a := spreadGain x` and `ring_nf` (the products `a*m`, `m*(3-2a)^2*H` are atoms).

**For II.D (E.JW).** In the notation of the paper let `b_i = a + p_i`, `f_ij = f_ji`, `M' = 52.5β/3.96`, `N' = 245β/12`. The projection coefficient is, by D8, `α_iα_j c_ij = (p_i-p_j) s²x_ix_j/√63 + √63 s (b_i x_i Y_ji - b_j x_j Y_ij)`. After `c² ≥ 2f_0c - f_0²` the part linear in `Y` is absorbed by D6 with
`F i j = 1 - M' * x j * b j * f i j` (one formula for both orders), `l = spreadGain x`. The cost is then expanded by R3 with `φ i j = M' x_j b_j f_ij` and R2. Checked exactly (60 random `x`, `p_i = τ(1/x_i - 1)`, random symmetric `f`): with weights `(x_i-x_j)²/(49d)` over `i < j`,
`-.308 m·rowCost(F)/(49d) + mN'⟨XY(2nf/(X+Y) - f²)⟩ = -.308 m[(1-A_*) - (3-2A_*)²H_*/3] + mN'⟨XY(2Lf/(X+Y) - D f²)⟩` with the paper's `n_ij, L_ij, D_ij`. So II.D needs exactly: `third_harmonic_core`, `cubic_square_completion`, `rowCost_one`, `rowCost_one_sub`, `integral_cubic_link`. The paper's `𝒲'`, `U`, `A'` are not needed.

## 4. Numerical checks (scripts in `…/scratchpad/p2/py/II.B.2/`)
* `exact.py` (fractions; 14 random and degenerate `α`, including `α = (3,0,…,0)` and `α = (1,…,1)`; random cubic harmonics with 9 target components, of which 2 are orthogonal to the range of `A`): ladder norm at degree 3, `6/13 DM_3 - WM_3 = (22/13)∑x_i‖P_2ξ_iy‖²`, `∑_jY_ij = 0`, `P_3 = 9∑(x_i-x_j)Y_ij`,
  linear part and cost of (TR) for random `B, δ`, (SC) for `F = 1` and random `F, l`, the row identity R2, (E.TC). All equalities exact, all inequalities true.
* `maps.py`, `eval.py`, `raw.py` (floats): the rotationally symmetric harmonic maps `u = (cos r(θ), sin r(θ) ω) : S⁶ → S⁶`, `r'' + 5 cot θ r' = 5 sin r cos r / sin²θ`, with `r'(0) = 6.13995` (even degrees and odd degrees both present; `s = .98772`, `d = 1/6`, `z = .25238`, `x = (7/6,…,7/6,0)`) and `r'(0) = 30.559`.
  (S1)–(S3), (Ra), (Rb), `WM_1 = -(2/9)sd`, (E.S), both lines of (E.S1), `∑(λ-6)q = 1`: errors `≤ 1e-12` (first map), `≤ 3e-7` (second, truncation). Margins: odd tail `.0116`, `.0145`; (E.TC) `.0031`, `.0029`; target left side `-.0556`, `-.0653`; it equals the sum of the three deficits to `4e-13`.
* `iid.py` (fractions): R3, R2 and the (E.JW) bookkeeping above, 60 cases; `81(j²+7j-30)² ≤ 169(λ_j-24)(λ_{j+2}-24)` and `.2j(2j+3) ≤ .4λ_j - 4.2` for `3 ≤ j < 400`.
* `misc.py` (fractions): A4 with the recursion for `S` (400 cases), A7 (200), R4, R2, R3 with zero entries of `x` and `0/0 = 0` (200), R5 (4000 random finitely supported sequences with `X` at its extreme value).
* `d8.py` (fractions): D8, the Gram table of S1, D4(a).
* Not tested by a separate script: A1–A3, A5, A6, A8 (elementary) and C3, C4 (only through (S3) on the two maps).
* Constants of the paper: `1.75λ-6, 3/2, 9/2, 5`; `-162, 16, 36, 14`; `13/11, 3/22, 13/44, 9/22`; `623.7`; `(3.96)²·49/(4·623.7) = 77/250 = .308` exactly; `11.7, 6/13, 5.4, .4`; `81/169`; `.66, .852, .02, .10, .13, .36, .18`; in (E.JW) `.308M' = N'/5`. **All correct.**

## 5. Margins
`.308`: 0 (exact). Row identity: 0 (exact). `.2j(2j+3) ≤ .4λ_j - 4.2`: `1.4(j-3)`, used for `j ≥ 5`, so `≥ 2.8`. Tail: `κ²/(pp') = .2765` at `j = 5`, increasing to `81/169 = .479` (< 1; it exceeds 1/4, so a termwise Cauchy–Schwarz without A4 does NOT suffice). (TR): the loss is `(2/441)(δ_i + ∑_jB_ij)²` per row and all components that the test does not see.

## 6. Risks and differences from the paper
1. `sixHarmonics` stores `q 1 = M 1 = N 1 = 0`. The true `weightedMass u 1`, `weightedPair u 1` enter (Ra), (Rb); never use `(sixHarmonics u x).N 1` for `P_3`.
2. The even sum contains `j = 0`: `λ_0 = 0`, `c_0 = -8`, `q_0 = B/t`, `M_0 = |ū|²∫ζ/t = 0`, `N_0 ≠ 0` in general. Nothing special to do: the identities hold for all `j ≥ 0`.
3. `x 0` is the largest eigenvalue (`hF.antitone`); it is used only in C10. `rowCost`, `cubicEntry`, D5, D6 do not need the order.
4. `Lp` elaboration: keep A2, A3, A4, A7, A9 abstract and instantiate by terms. In C6 first `obtain` the classes as opaque variables with their a.e. equations.
5. Index arithmetic `2*(i+1)+5` / `2*i+5+2`, `2*(i+2)+1` / `2*i+5`, `1+2` / `3`: use `show`, `Nat` `rfl`, or `congrArg`, not `rw`. Decimals: `norm_num` before `linarith` if it fails on `0.396 / 63`.
6. `R2`: `pairAverage` sums over `Finset.Ioi i` and divides by `49 * spread x`; treat `spread x = 0` separately. `Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag` has the summand `f j i + f i j`.
7. The third identity (S3) needs `Δ(homExt (en * u_α))`: two derivatives of `|∇u|²`; smoothness is `contDiffOn_gradNormSq` ✔. Do not use `contDiffOn_homExt_gradNormSq` ✔ from `SixSphere/MeanEnergy.lean` (correct, but it drags in all of II.A).
8. Linter: `omit [∀ j, (H j).HasOrthogonalProjection] in` for A4, A8; A5 has no `𝓗`.
9. For FILL.md, departures from the paper: (i) (E.S) is not solved for `m, k_e`; two termwise combinations over all degrees replace (E.S), (E.S1), and `P_3`, `Ψ` are not introduced; (ii) (E.TR) is proved by testing `P_2(ξ_iu_3)` with explicit quadratic harmonics (fourth moments only), not by the tensor `C_{i;jkl}`;
   (iii) the inversion of the rank-one form and the Cauchy step are replaced by the explicit parameter `l = A_*`, so zero axes need no limit; (iv) the planar vectors `b_j` are replaced by the recursion of A4; (v) the target follows from a new intermediate statement `third_harmonic_core`.
