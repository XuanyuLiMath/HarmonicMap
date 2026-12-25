# PART2_PLAN: `pr:high` (`d = 6`, `k ≥ 7`)

Chapter-level decomposition of `main.tex` Part II (lines 833–4177), one Lean lemma per chapter. **Finished on 2026-12-25: every chapter lemma, the glue for `link_classification_d6_high`, `main_n7_high` and
`radial_isometry_satisfies_hypotheses` are proved** (axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry` in `HarmonicMap/`). The entries in §3 give the commit and the files of each chapter; the text below the status
line of an entry is the plan written before the proof. Departures from the paper and the review of all of Part II are in `FILL.md`.
The three statements in `Statement.lean` and the definitions in `HarmonicMap/Defs/SixSphere*.lean` are approved and **FROZEN** (2026-12-22, commit `877c543`; checks in `CLAUDE.md`).
The chapter lemmas in `HarmonicMap/SixSphere/` are intermediate and are not frozen.

Branch `n7-high`. Baseline: `main` at `245fc58`. Pin: Lean 4.36.0, Mathlib v4.36.0 (unchanged).

## 1. What was added

| file | content |
|---|---|
| `HarmonicMap/Statement.lean` | `link_classification_d6_high`, `main_n7_high`, `radial_isometry_satisfies_hypotheses`; header docstring updated. No existing statement changed. |
| `HarmonicMap/Defs/SixSphere.lean` | `s, B, t, z, w, e_*, R₀, Z₀, m`, `d`, `A_*`, `R`, singular frame; the bounds (E.1), (E.13), (E.17) |
| `HarmonicMap/Defs/SixSphereArray.lean` | arrays `Y_f + C_L`, reduced trace `H^{[r]}`, the family `TestCoeffs` with the tests (E.10), II.5, (E.20) |
| `HarmonicMap/Defs/SixSphereMoments.lean` | `φ`, `μ`, `Γ_i`, `χ_i`, `ν_ij`, `a_*`, `Var((φ - r)²)`, admissible constants `C` in (E.ID) |
| `HarmonicMap/Defs/SixSphereHarmonics.lean` | `u_j`, `q_j, M_j, N_j`, `θ`, `θ_4`, `U`, `v_*`, `r_o`, `δ_φ`, `k_e` |
| `HarmonicMap/Defs/SixSphereComparison.lean` | every coefficient of (E.12) as a function of the test and the constants; (E.25a), (E.25b) |
| `HarmonicMap/Defs/SixSphereExterior.lean` | exterior products, `ℛ`, `𝒥`, `L_A`, `U_A`, `D'_j`, strain quantities `Z`, `U`, `ℐ`, `ℱ` |
| `HarmonicMap/SixSphere/*.lean` | the 17 files of §3 (18 `sorry`s at the start, none now) and the files with their proofs |

`main_n7_high` follows from `link_of_homogeneous` and `link_classification_d6_high` by the glue of `main_n6` (about 20 lines).

### Conventions introduced (approved 2026-12-22)

- `x : Fin 7 → ℝ` is **decreasing**, so the paper's `X = x_1` is `x 0` and `x_7` is `x 6`. The orthonormal basis `e` and
  `x` are data (`IsSingularFrame u e x`: `⟨A e_i, A e_j⟩ = s x_i δ_ij`), because the paper fixes them once.
- `spread x` is the paper's `d`; the link dimension is the numeral `6`.
- Quotients use Lean's `x / 0 = 0`. This matches the paper's "omit terms with zero norm / zero weight". The only separate
  convention is `pairRatio x = 1` for `d = 0` (paper: `R = 1` at `d = 0`).
- All tests of Part II are one family. With `V = A ξ / √s` and `p` diagonal in the singular frame,
  `W = Y_{F - χ u} + (∂u) Lᵗ`, `F = (a + p) V + c ū / √s`, `L = (b + k_Z p) A / √s`, `χ = χ₀ + ℓ (V · ū)`.
  In all three tests `T_full - (diagonal part) = -√s W`.

## 2. The glue

```
isometry_or_initialBounds            II.1   u = A ξ, or a singular frame with (E.1)
  firstTest_trace_nonneg             II.2   0 ≤ H^{[7]}(W) for (E.10)
    comparison_sum_nonpos            II.3   (E.12) ≤ 0 for every admissible choice of constants
      reducedBounds_of_comparison    II.4   (E.13)
        spreadBounds_of_reducedBounds   II.5   (E.17)
          sevenTest_trace_nonneg     II.6   (E.20)
            lastSums_nonpos          II.D   (E.25a), (E.25b)
              lastSums_exclusion     II.7   False
```

| lemma | consumes from earlier chapters | appendix lemmas used in its proof |
|---|---|---|
| II.1 `isometry_or_initialBounds` | – | II.A.1, II.A.2, II.A.3 |
| II.2 `firstTest_trace_nonneg` | (E.1) | II.A.1 (only the definition of `H^{[r]}`), II.B.1 |
| II.3 `comparison_sum_nonpos` | (E.1), `H^{[r]}(W) ≥ 0` | II.A.1, II.A.3 (one-axis bound), II.B.1–II.B.5 |
| II.4 `reducedBounds_of_comparison` | (E.1), (E.12) | II.B.1, II.C |
| II.5 `spreadBounds_of_reducedBounds` | (E.1), (E.13) | the *proofs* of II.2 and II.3; II.B.1–II.B.5, II.C |
| II.6 `sevenTest_trace_nonneg` | (E.1), (E.13), (E.17) | the column formula of II.2; II.B.1 |
| II.D `lastSums_nonpos` | (E.1), (E.13), (E.17), (E.20) | the *proof* of II.3; II.B.1–II.B.5, II.C |
| II.7 `lastSums_exclusion` | (E.17), (E.25a), (E.25b) | – (real numbers only) |

Every edge into a chapter is a Lean hypothesis, except the appendix lemmas (called inside the proof) and the two
edges marked "*proofs*", which are the subject of the next section.

### 2.1 One structural decision: a core inequality inside II.3

II.5.2 and II.D do not apply (E.12). They repeat its derivation with a diagonal correction `p`, which changes `G`, `D₀`,
`D_F` and `V_c` and adds terms. If II.3 is filled exactly as stated, that derivation is needed three times.

**Proposal.** Prove II.3 through one internal lemma at the stage of (E.GC) (lines 1599–1617), valid for every member of
`TestCoeffs`, *including* `p ≠ 0`, and without stability:

> [right side of (E.B1)] + β · [right side of (E.GD)] + (mean and linear adjustments) ≤ −β H^{[r]}(T_full) / (s t) + (explicit diagonal terms).

II.3 then takes `p = 0`, II.5 takes `stressTest x`, II.D takes `sevenTest τ x`. This is the most useful refactor in Part II:
I estimate it saves 1,500–2,500 lines. The three chapter statements do not change. Its exact form should be fixed at the
start of the II.3 stage, together with the shared product bound (E.AX), which II.3.2, II.5.2 and II.D.1–2 all use.

A second shared piece is the column formula (E.8)–(E.9), used by II.2, II.5.1 and II.6: state it once, for general
linear `p`, `f` and a target vector orthogonal to the retained columns.

### 2.2 Helper facts used by several chapters

The chapter lemmas do not export these. Each should be one general lemma, placed before its first use.

| helper | paper | used in |
|---|---|---|
| (E.L), (E.Q): norms of multiplication by `ξ_i` between degrees, for every `d` | 2888–2911, 2950–2956 | II.B.1–II.B.4, II.2 (`4/21`), II.5.2, II.6 (`7/33`, (E.22)), II.D |
| (E.A3): `H^{[r]}` for linear and constant `f`; (E.A4): the operator `𝒯` | II.A.1 | II.1.3, II.3.2, II.5.2, II.B.3, II.D.1 |
| (E.AX): lower bound for `∫ \|∇u\|² f²`, `f` linear | II.3.2 | II.3.2, II.5.2, II.D.1–2 (it proves the condition `IsLinearBound` on `D_f`) |
| column formula (E.8)–(E.9) | II.2 | II.2, II.5.1, II.6 |
| core inequality of §2.1 | (E.GC) | II.3, II.5.2, II.D |
| square completion in (E.TC) with general multipliers | II.B.2 | II.B.2, II.D.4 |
| absorption of the even series (E.26) | II.4.2 | II.4, II.5.3, II.D.3 |

## 3. Lemma by lemma

Sizes are lines of Lean, statement and proof. *Existing* names are in this repository unless marked Mathlib. All finite
checks are for the kernel (`norm_num`, `nlinarith`, `positivity`); no `native_decide`, and none needs a box subdivision.

### II.A.1 — `ArrayTrace.reducedTrace_eq` (lines 2630–2712) — **shared with Part III**

- **Status (2026-12-23):** proved, with (E.A3), the symmetry of the current and (E.A4); standard axioms only. Tree: "Headline 5" of `BLUEPRINT.md`. All
  statements hold for every `d, k` and all real `r, h`; no extra hypothesis is needed.
- **Proves** (E.A1)–(E.A2) for every `d, k, r, h` and every harmonic link: the closed formula for `H^{[r]}(Y_f + C_L)`, and its polarization `reducedBilin_eq`.
- **For its users:** `reducedBilin_self`, `reducedTrace_self` (pairings of `P`), `reducedBilin_const` (`Y_b`, `b` constant), `reducedBilin_conformal` (`C_L`),
  `reducedTrace_clm`, `reducedBilin_self_clm`, `arrayForms_six` ((E.A3), in any orthonormal basis of the source), `reducedTrace_add_smul` (sums of arrays).
- **(E.A4):** `hasSum_degreeCurrent` and `degreeCurrent_bounds`; for a link, `integral_currentPairing_clm_bounds`. The contribution of degree `j` is an exact
  formula, for `d = 6` the one for `ℓ_j` that II.B.3 uses (line 3232).
- **Finite checks:** none. **Size:** 2,898 lines (the first estimate was 500–700, without (E.A4)). **Risk: none left.**

### II.A.2 — `Strain.strain_inequality` (lines 2714–2829, II.1.1) — **shared with Part III**

- **Status (2026-12-23):** proved; standard axioms only. Tree: "Headline 4" of `BLUEPRINT.md`. The statement is
  unchanged and true as written; no extra hypothesis is needed.
- **Proves** both rows of (E.2) for `k ≥ 6`.
- **For Part III:** `derivative_estimate` is (E.A5) for any constants `(a, b)` with `D₀ A ≤ 1`; `strain_trace_inequality` is equation (8), for every
  `k ≥ 6`; `strain_inequality_six` is equation (7).
- **Shorter than planned.** The second-order geometry foreseen here (`Δ|∇u|²`, `Δ(F Fᵗ)`, the Ricci term) is not needed: the weak equation of the
  fields `Z_i` (`shiftedJacobiBilin_conformalField`, proved for every `d`), tested with `φ⁻² F Fᵗ Z_i`, gives the same identities. The limit `ε → 0`
  needs no dominated convergence, because the error is at most `C ε` pointwise after (E.A5) is applied.
- **General lemmas, every dimension:** `Link/Hessian.lean` (diagonal frame, `|∇|∇u||² ≤ (1 - 1/d) |∇du|²`, integrated Bochner identity),
  `Link/TensorField.lean` (trace of `H` over `(f P - ψ Q) b`), `LinearAlgebra/TraceFree.lean`, `LinearAlgebra/OrthonormalTrace.lean`.
- **Finite checks:** two one-variable inequalities on `[0, 1]` (lines 2810–2811), `4κ(1 + 3b)³ ≤ 675 b / 2` and `M² ≤ 16κ` in two rows.
- **Size:** 2,119 lines (the first estimate was 2,000–2,600). **Risk: none left.**

### II.A.3 — `Projection.projection_bounds` (lines 2831–2875, II.1.2) — **shared with Part III**

- **Status (2026-12-23):** proved; standard axioms only. Tree: "Headline 6" of `BLUEPRINT.md`. The statement is unchanged; no extra hypothesis is needed.
- **Proves** `T < .394`, `l_1 < .2943 E`, `l_1 + l_2 < .55 E` and `∫ (u·ū)² ≤ B (B + .055 E)`, for `k ≥ 6`, `E ≥ 6`; the bounds for `l_i` hold for all
  unit vectors and all orthonormal pairs of the source.
- **Consumes** II.A.2 (second row) through (E.A6).
- **For Part III:** `projection_inequality` is (E.A6) for every `k ≥ 6`; at `k = 6` it is equation (12).
- **General lemmas:** `Link/SingularValues.lean` (singular vectors of `du`, every `d`), `sq_integral_le_of_sq_le` (Cauchy–Schwarz from a pointwise
  inequality), `exists_rotation_orthogonal` (rotation of an orthonormal pair).
- **Size:** 1,283 lines (the first estimate was 600–800). **Risk: none left.**

### II.B.1 — `DegreeCoupling.degree_coupling` (lines 2883–2996)

**Proved** (commit `bc70a52`, statement unchanged): `Defs/QuadraticOp`, `LinearAlgebra/SymmTraceFree`, `Analysis/QuadraticLadder`, `Sphere/QuadraticEnergy`, `SixSphere/DegreeCoupling`; 1,500 lines.

- **Proves** (E.PL), (E.Q) as `M_j ≤ 2j q_j / (2j + 7)`, (E.27), `θ ≥ 0`, and `θ ≥ 1 - 5 √(d/6)`. Uses no equation, only smoothness.
- **Existing:** `sphereMul_mem_of_succ`, `sphere_ladder_identity`, `sphere_harmonicLadder` (all `d`),
  `sphere_energy_inner_mul`, `sphere_inner_moment` (second moments), `sphere_l2_parseval`, `sphere_dirichlet_parseval`.
- **New:** (E.L) and (E.Q) on `S⁶`; moments of order 4, 6 and 8, restricted to quadratic forms; the norm `1/4` of
  multiplication by `|P ξ|²` from degree `j` to `j + 2`.
- **Shortcut to try:** the paper proves the `1/4` bound with Jacobi polynomials. A symmetric tridiagonal argument from the
  existing ladder may avoid them; if not, this item grows by about 400 lines.
- **Finite checks:** combination of the moment coefficients `14/143, 4/143, 16/143, 8/143, 2/63, 16/121` into
  `.098, .106, .056, .020`, then into (E.27).
- **Size:** 1,000–1,400.

### II.B.2 — `ThirdHarmonic.third_harmonic_inequality` (lines 2998–3125)

**Proved** (commit `9189ba2`, statement unchanged, no open input): `Defs/CubicCoupling`, `Analysis/BandOperator`, `Sphere/QuadraticClasses`, `SixSphere/{ThirdHarmonicScalar, Spectral*, Cubic*, ThirdHarmonic*}`. 2,400 lines. `third_harmonic_core` is the
inequality before the estimate of the third harmonic; II.D uses it.

- **Proves** (E.B1), with the `H_*` term of (E.TC) kept (II.5 and II.D need it; II.3 drops it).
- **Consumes** (E.L), (E.Q) from II.B.1.
- **Existing:** `sphere_green_identity`, `sphere_l2_parseval`, `sphere_dirichlet_parseval`; `HarmonicMap/Link/LinkMoment.lean`
  as a model for the cubic coupling.
- **New:** the two spectral identities (E.S); the coefficients `z_ij` of the cubic part and (E.TR); inversion of a rank-one
  perturbation of a diagonal form; the planar vectors `b_j` with prescribed products (line 3044).
- **Finite checks:** `(3.96)² · 49 / (4 · 623.7) ≤ .308`; `81 (j-3)(j+10) < 169 (j+8)(j-1)` for odd `j ≥ 5`.
- **Note for II.D:** the proof of (E.TC) is run again with modified row multipliers (E.JW), so state its square completion for
  general multipliers `F_ij`.
- **Size:** 1,300–1,700. **Risk: medium–high.**

### II.B.3 — `ExteriorProducts.exterior_product_estimates` (lines 3127–3295)

**Proved** (commit `ba905c6`, statement unchanged, no open input): (E.D) in `ExteriorIdentities`, `ExteriorDensity`; the arrays in `Sphere/{VectorArrays, TensorStep, DirStep, DirStepSums}`, `TensorLink`, `ThetaIdentity`, `FrameBounds`;
(E.PE2), (E.CT), (E.ZD) and `D'_j ≤ (17/8) X n_j` in `ExteriorDegree`; (E.PE) in `Defs/CurrentStep`, `Sphere/{GradPairing, OddTestFunction}`, `CurrentBrackets`, `CurrentPairing`, `CurrentBessel`, `ExteriorSeries`, `ExteriorCurrent`;
(E.PD) in `ExteriorTail`, `ExteriorWedge`, `ExteriorGap`; the target in `ExteriorProducts`. About 5,600 lines in all.

- **Proves** (E.D), (E.PE), (E.PE2), (E.CT), (E.ZD), the bound for `D'_j` (`j ≥ 4`) and (E.PD).
- **Consumes** (E.L), (E.Q), (E.A4).
- **Existing:** `sphere_green_identity`, the harmonic projections of `Defs/Harmonics.lean`, `sphere_dirichlet_parseval` (gap 18
  above degree one for (E.PD)), `laplacian_homExt_conformalField`.
- **New:** `L²` calculus of `Λ²`-valued functions (`bivector` maps to a Euclidean space, so the vector-valued Parseval lemmas
  apply); projection of the current on gradients of odd harmonics; the eigenvalues `-j, j + 5` of `𝒯` on the two images.
- **Finite checks:** coefficient identities in `j` with `ν_j = (j+1)(j+4)`; `D'_j ≤ (17/8) U'_j` for `j ≥ 4`.
- **Size:** 1,600–2,100. **Risk: high** (longest identity chain of the part). I would split it into six leaves, one per display.

### II.B.4 — `AngularEnergy.angular_energy_estimates` (lines 3297–3331)

**Proved** (commit `87711a2`, statement unchanged, no open input): `Analysis/LadderNorms`, `Sphere/ParametricIntegral`, `SixSphere/{SpectralGapParity, AngularGapRegularized, AngularGap, CouplingScalar, CouplingResidual, CouplingSums,
CouplingAlpha, CouplingGeom, CouplingMass, AngularEnergy}`; 1,550 lines.

- **Proves** (E.AP) and (E.D1).
- **Existing:** `sphere_l2_parseval`, `sphere_dirichlet_parseval`, `sphere_bessel_one`, `shiftedJacobiForm` algebra.
- **New:** `φ = |V|` is only Lipschitz where `V = 0`; use `(φ² + ε)^{1/2}` or work with `φ u` in `W^{1,2}` through its cutoffs. The
  raising and lowering norms `7/33`, `32/143` come from (E.L).
- **Finite checks:** the determinant test for `(√(7q/33) + √(32U/143))² + 18U/44 ≤ .0385 (8q + 30U)`.
- **Size:** 700–900.

### II.B.5 — `AngularInverse.angular_inverse_estimates` (lines 3333–3445)

**Proved** (commit `137b4a9`, statement unchanged, no open input): `Defs/QuadraticSplit`, `Sphere/{QuadraticPart, AxisIntegrals, AxisIntegrability, AxisInequalities}`, `SixSphere/{AxisCrossMoment, WeightedOddMoment, AngularVariance,
InverseDefect, ProductMean, QuadraticLength, LengthPairing, WeightedMean, AngularInverse}`; 4,900 lines (1,200 of them, `QuadraticSplit` and `QuadraticPart`, are shared with II.6).

- **Proves** (E.INV) for `a_*`, (E.ID), (E.PM), its version for a general linear map (needed by II.5.2 and II.D), and (E.EM2).
- **Consumes** `Γ_i⁻² ≤ μ_i` from II.C.1.
- **Existing:** `sphere_integral_eq_zero_of_odd`, the polar formula in `Sphere/Polar.lean`, `sphere_bessel_one`.
- **New:** rotation formulas for `Γ_i - Γ_j`, `γ_i - γ_j` and `a_i - a_j` (regularize `φ² + ε`, pass to the limit); integrability of
  `ξ_i²/φ²`, which uses that at least three `x_i` are positive (this is why the lemma assumes `d ≤ 1.35`).
- **Finite checks:** only the determinant test with the condition on `C`.
- **Size:** 1,000–1,300.

### II.C — `LengthMoments.inverseMomentConstant_table`, `lengthVariance_le` (lines 3447–3726)

**II.C.1 proved** (commit `b994844`, statement of `inverseMomentConstant_table` unchanged, no open input): `Defs/LengthLaplace` and the files `SixSphere/{LengthLaplace*, LengthKernel*, LengthBeta*, LengthCrossing*, LengthComparison*,
InverseMoments}` (see the commit for the exact list); 4,400 lines.
**II.C.2 proved** (commit `7610c12`, statement of `lengthVariance_le` unchanged, now in `SixSphere/LengthVariance.lean`): `Defs/LengthCertificate`, `Sphere/{Isometry, PowerForm, PowerFormMoments,
PowerFormComparison}`, `SixSphere/{LengthCertificateCore, LengthCert*, LengthCertificates, SpreadBounds, LengthVariance*}`; 1,850 lines.

- **Proves** the six admissible constants `C` and the four variance bounds (E.V). Statements about seven real numbers; no link.
- **Existing:** `MeasureTheory` sphere integrals; Mathlib `Real.Gamma_mul_Gamma_add_half`, `Real.convexOn_log_Gamma`,
  `Complex.digamma_apply_add_one`.
- **New:** Gaussian representation of sphere integrals of `φ^s` (Laplace transform `∏ (1 + x_i t)^{-1/2}`); a single-crossing
  comparison lemma; `R` is decreasing and log-convex; (E.V2) with the convex quotient `R_*`.
- **Finite checks:** `R(3) = 256/175`, `R(5) = 192/175`, `R(6) = 16384/(1575 π²) < 1.055` (from `Real.pi_gt_d4`), `R(7) = 36/35`; the
  six products `(C - c_inv)(18 s C - 1 - η) ≥ c_inv η`; four quadratics in `d` for (E.V).
- **Size:** 1,500–2,000. **Risk: medium.** Independent of everything else, so it can run in parallel from the first day.

### II.1 — `InitialBounds.isometry_or_initialBounds` (lines 885–1208)

- **Status (2026-12-23):** proved; standard axioms only. Tree: "Headline 7" of `BLUEPRINT.md`. The statement is unchanged; no extra hypothesis is needed.
- **Proves** the dichotomy "isometry, or (E.1) in a singular frame".
- **Consumes** II.A.1–II.A.3.
- **For later chapters:** `exists_matched_frames` (source and target bases of a rectangular matrix, decreasing), `reducedTrace_nonneg` (stability on the columns of
  any array `Y_f + C_L`), `reducedBilin_average` and `reducedBilin_matched` (the forms that contain `ū` or `C_L`), `height_nonneg`,
  `sq_integral_energy_laplacian_le` (stress against trace-free Hessians), `harmonicComponentSq_zero`, `harmonicComponentSq_one` and `hasSum_degree_tail`
  (masses by degree).
- **Size:** 3,814 lines (the first estimate was 1,500–1,900). **Risk: none left.**

### II.2 — `EightColumns.firstTest_trace_nonneg` (lines 1210–1336)

- **Status (2026-12-23):** proved; standard axioms only. The statement is unchanged.
- **For later chapters:** `column_excess_ge` (the column formula (E.8)–(E.9) for any linear part, mean part and weight, also for `w₀ · b ≠ 0`),
  `reducedTrace_nonneg_of_omitted` (omitting `k - r` columns), `exists_basis_perp` (an orthonormal target basis with many vectors perpendicular to a
  subspace), `integral_gradNormSq_linear_mul_height` and `linear_mul_height_gap` (energy and spectral gap of `(χ₀ + ⟨ξ, a⟩) (u · b)`), `testField_eq_columnField`,
  `normSq_normalizedHarmonic_le`, `sum_normSq_normalizedHarmonic`.
- **Files:** `Defs/ColumnField`, `Link/ColumnForms`, `SixSphere/{ColumnFormula, OmittedColumns, LinearHeight, EightScalar, FirstColumn, EightColumns}`.
- **Size:** 1,767 lines (the first estimate was 700–900). **Risk: none left.**

### II.3 — `Comparison.comparison_sum_nonpos` (lines 1338–1675)

**Proved** (commit `f188fc8`, statement unchanged) from `degree_coupling`, `lengthVariance_le` and the statements of `third_harmonic_inequality`, `exterior_product_estimates`, `angular_energy` and `angular_inverse_estimates`, which are
still open: `Defs/{ComparisonCore, PlainCore}`, `Calculus/Bivector`, `Analysis/BandOperator`, `Sphere/{VectorArrays, TensorStep}`, `SixSphere/{Test*, Core*, Even*, Exterior{Density, Identities, Tail}, TensorLink, ThetaIdentity,
FrameBounds, NormalizedFrame, AngularFrame, MeanCoupling, ComparisonCore, Comparison}`; 9,200 lines (about 4,000 of them belong to II.B.3 and II.B.2). `core_comparison` is the inequality for every test, used again in II.5 and II.D.

- **Proves** (E.12) for a plain test (`p = 0`, `a + b = 1`, `c > 0`, `r ∈ {6, 7}`) and every admissible choice of constants.
- **Consumes** (E.1), II.A.1, all of II.B.
- **Existing:** `reducedTrace` algebra from II.A.1; `sphere_l2_parseval` for the even series.
- **New:** (E.GD), (E.AX), the core inequality of §2.1, summation over even degrees (summability of `λ_j q_j` for a smooth link).
- **Finite checks:** none numeric. The coefficient collection is `ring`/`field_simp` in the constants.
- **Size:** 2,000–2,600. **Risk: high** (bookkeeping). The definitions in `Defs/SixSphereComparison.lean` already carry the coefficients, and I
  checked numerically that they reproduce the constants of the paper before the tables of II.4, II.5.3 and II.D (`L, T_0, D_s, F_1, L_0, J_*, D_H, D_-, T_f, K_1`).

### II.4 — `FirstReduction.reducedBounds_of_comparison` (lines 1677–1918)

**Proved** (commit `c6a3e61`, statement unchanged) from `degree_coupling`, `lengthVariance_le` and the statements of `angular_inverse_estimates` and `inverseMomentConstant_table`, which are still open:
`Defs/{DirStep, Reduction}`, `Sphere/{DirStep, ParityParts, ProjectionParity}`, `Analysis/EvenAbsorption`, `SixSphere/{AngularLength, DegreeParity, DegreeSums, CoupledScalars, Reduction*, FirstReduction}`; 3,800 lines
(about 1,900 of them are shared with II.B.3, II.B.4 and II.3).

- **Consumes** (E.1), (E.12) as a hypothesis, II.B.1, II.C (rows 1–3).
- **Existing:** nothing specific; `Defs/FiveSphereData.lean` and `FiveSphere/Rounding.lean` show the pattern "real data in a structure, then
  scalar lemmas".
- **New:** the absorption of the even series (E.26), stated for reuse in II.5 and II.D.
- **Finite checks:** three rows of constants (lines 1692–1697); the tables at 1719–1724 and 1828–1833; the concavity tests at `d = .4, 1.35`
  and `.20, .40`; the final quadratic for row C.
- **Size:** 1,000–1,300.

### II.5 — `StressTest.spreadBounds_of_reducedBounds` (lines 1919–2288)

**Proved** (commit `eff0c23`, statement unchanged) from the core inequality of II.3 and the statements of the appendix lemmas that are still open: `Defs/StressCore`, `SixSphere/{StressFrame, OddGap, StressColumn, CoreUses, StressScalar,
StressRows, StressMean, StressDiagonal, AxisEnergy, LinkScalars, StressGain, CoreEven, StressEven, StressCore, StressTest}`; 3,500 lines.

- **Consumes** (E.1), (E.13), the core inequality of II.3 with `p ≠ 0`, the column formula, II.B.1–II.B.5, II.C (row 4).
- **New:** the diagonal correction (E.18)–(E.19); the gain `.060 R m` from `H_*`.
- **Finite checks:** the tables at lines 2149–2153 and 2207–2211; two positivity checks for `q`; the cubic
  `.00439616 - .0043668δ - .066845δ² + .04448δ³ > 0` on `[0, .16]`.
- **Size:** 1,500–2,000 with the core inequality, about 800 more without it.

### II.6 — `SevenColumns.sevenTest_trace_nonneg` (lines 2290–2551)

**Proved** (commit `2c469aa`, statement unchanged, no open input): `Sphere/DegreeGap`, `Link/MeanOfHeight`, `SixSphere/{SevenScalar, SeventhExcess, SeventhProduct, SeventhPairings, SeventhMean, SeventhColumn, SevenColumns}` on top of
`Defs/QuadraticSplit` and `Sphere/QuadraticPart`; 3,500 lines without the last two. The bullet points below describe the paper's route; the proof uses another one (see FILL.md).

- **Consumes** (E.1), (E.13), (E.17), the column formula, (E.L).
- **New:** the pairing with `Λ = ∑ ξ_i e_i / √x_i` (needs `x_7 > 0` from (E.17)) and (E.22); `∫ y_L⁴ ≤ 8 L_y⁴`.
- **Finite checks:** `2n⁴ + 203.8n³ + 912.8n² + 177.2n - 2187 > 0` and `7n³ + 76n² - 180n - 800 > 0` for `n ≥ 4`; the quartic `r⁴ + 6r² + 8.84r + 5.86 ≤ 8(1+r²)²`;
  the discriminant of `6.435L² - 17.99LH + 14.02H²`.
- **Size:** 1,100–1,500.

### II.D — `LastTests.lastSums_nonpos` (lines 3728–4177)

**Proved** (commit `f9e0952`, statement unchanged, no open input): `Defs/{LastRows, OddReserve}`, `SixSphere/{OddReservePair, OddReserveSums, OddReserve, LastScalar, LastTail, LastCollect, LastAdmissible, LastTests}` on top of the core inequality
of II.3; 3,100 lines.

- **Consumes** (E.1), (E.13), (E.17), (E.20), the core inequality of II.3, the general square completion of II.B.2, II.C (rows 5–6).
- **New:** (E.D2)–(E.D3); the odd exterior product (E.JW).
- **Finite checks:** three tables (lines 3737–3741, 3918–3922, 3942–3946) and the collection of coefficients (lines 4132–4150).
- **Size:** 1,700–2,300 with the core inequality. **Risk: medium–high.**

### II.7 — `Exclusion.lastSums_exclusion` (lines 2553–2619)

- **Status (2026-12-23):** proved; standard axioms only. The statement is unchanged.
- **For II.D:** `correctionMass_le`, `correctionMass_le_div` (bounds for `T = ∑ x_i p_i²`), `spread_mul_pairRatio_ge` (`R ≥ 1 - 6 d`), `sq_sub_one_le_spread`.
- **Size:** 300 lines (the estimate was 200–300). **Risk: none left.**

### Headline items

- `main_n7_high`: glue proved (commit `ae89883`); it depends only on `link_classification_d6_high`.
- `radial_isometry_satisfies_hypotheses`: proved, standard axioms only (`Model/RadialIsometry.lean`, 300 lines).

## 4. Shared with Part III (`k = 6`, lines ≥ 4179)

I checked every reference from Part III into Part II.

| Part II item | used in Part III | consequence for the Lean statement |
|---|---|---|
| **II.A.2** strain | cited at line 4502; (E.A5) at 4504 | `strain_inequality` is stated for `k ≥ 6`. At `k = 6` it gives Part III's eq. (7) (first row times 9/4). |
| **II.A.3** projections | cited at lines 4579, 4590; (E.3), (E.A6) at 4578 | `projection_bounds` is stated for `k ≥ 6`, `E ≥ 6`. At `k = 6` it gives eqs. (14), (15). |
| **II.A.1** arrays | not cited; the operator `𝒯` of (E.A4) is defined again near 4470 and 5249 | `reducedTrace_eq` is stated for all `d, k, r, h`; put `𝒯` in a general file. |
| **II.B.1** (E.L) | not cited; restated at 4838–4850 and used near 7313 | prove (E.L), (E.Q) for general `d` in `HarmonicMap/Sphere/`, not in `SixSphere/`. |
| **II.B.2–II.B.5** | not cited by label | no obligation. The spectral identities (E.S) and the `Λ²` calculus of II.B.3 are worth stating without `k ≥ 7`; they already are. |
| II.1.3 | parallel argument in Part III §1.3 | the majorization lemma should be a separate real-variable lemma. |
| II.C, II.D, II.2–II.7 | not used | specific to `k ≥ 7`. |

So the only *hard* dependencies of Part III are II.A.2 and II.A.3. **II.B is not a dependency of Part III**, except that its first
page, (E.L), is restated there.

## 5. Order of work and cost

The sizes below are the first estimates. The four finished items (II.A.1, II.A.2, II.A.3, II.1) have 10,114 lines together; their estimates add up to
4,600–6,000. Only II.A.2 stayed inside its estimate.

| stage | lemmas | lines | depends on |
|---|---|---|---|
| 0 | II.7, converse `radial_isometry…`, `main_n7_high` glue | 400–700 | – |
| 1a | II.A.1, II.A.2, II.A.3 (shared with Part III) | 3,100–4,100 | – |
| 1b | II.C (parallel to 1a) | 1,500–2,000 | – |
| 1c | II.B.1, then II.B.2–II.B.5 | 5,600–7,400 | II.B.5 uses II.C.1 |
| 2 | II.1, II.2 (with the general column formula) | 2,200–2,800 | 1a, (E.L) |
| 3 | II.3 (with the core inequality of §2.1) | 2,000–2,600 | 1a, 1c |
| 4 | II.4, II.5, II.6, II.D | 5,300–7,100 | 1b, 1c, 2, 3 |
| | **total** | **20,000–27,000** | |

For comparison, the repository has 16,800 lines at `main`, and the `n = 6` stage added 6,900.

**Time.** By the commit log, the `n = 6` stage took 9.5 hours of wall-clock time from the statement to the last proof. At that rate Part II
is about 27–37 hours of my running time. This is an extrapolation, not a measurement; II.A.2, II.B.3 and II.3 could each exceed it.

**Memory.** The machine has 16 GB. A build next to two running agents failed today with unreadable `.olean` files, so I would use
at most three Lean processes at a time for this part.

**Main risks**, in order: II.B.3 (long identity chain),
II.3 (bookkeeping, and the core inequality must be general enough for II.5 and II.D), II.B.2 with its second use in (E.JW).

### Reuse search (Mathlib at the pin; external projects not yet searched for Part II)

| need | Mathlib v4.36.0 | consequence |
|---|---|---|
| majorization, eigenvalue alignment (II.1.3, II.A.3) | `Analysis/Convex/Birkhoff.lean`, `Analysis/Convex/DoublyStochasticMatrix.lean` | use |
| spectral theorem for `AᵗA` (II.1) | `Analysis/InnerProductSpace/Spectrum.lean`, `Analysis/Matrix/Spectrum.lean` | use |
| log-convexity of `Γ` (II.C) | `Real.convexOn_log_Gamma`; `digamma`, but no series for its derivative | second differences of `log Γ` to be proved |
| bounds for `π` (II.C) | `Real.pi_gt_d4` | enough: `R(6) < 1.055` needs only `π > 3.1402` |
| fourth, sixth and eighth moments (II.B.1) | no Wick or Isserlis formula, no Gaussian moment lemmas | build, for quadratic forms only |
| Jacobi or Gegenbauer polynomials (II.B.1) | only `ShiftedLegendre` | avoid, see II.B.1 |

As `CLAUDE.md` asks, the external search (Zulip, open pull requests, the projects in `REUSE.md`) must be done for each new block before
it is built, and recorded in `REUSE.md`.

## 6. Checks of the new statements

- `lake build` is green. `main_n4`, `main_n5`, `main_n6` still depend only on `propext`, `Classical.choice`, `Quot.sound`; the new results add only
  `sorryAx`. `.blueprint/sigSweep.sh 245fc58` reports no changed or removed header.
- Two independent reviewers compared every formula and constant with `main.tex` and looked for counterexamples: one for II.1–II.7, II.A, II.C, II.D,
  one for II.B. They found no false or mis-transcribed statement.
- A separate check of what each chapter consumes found two facts that II.3, II.5 and II.D use and that the II.B lemmas did not export. Both are
  now included: `M_j ≤ 2j q_j / (2j + 7)` for all `j ≥ 2` in `degree_coupling`, and (E.PM) for a general linear map in `angular_inverse_estimates`. They were added after
  the review; I derived them by hand from the paper.
- `lastSums_exclusion` was searched numerically twice, without a counterexample. This is evidence, not a proof.
- The chapter lemmas II.2–II.6 and II.D are steps of a proof by contradiction. Once `pr:high` is proved, no link satisfies their
  hypotheses; they were checked for agreement with the paper, not for non-vacuity. The appendix lemmas II.A and II.B assume no contradiction and
  have content of their own.
