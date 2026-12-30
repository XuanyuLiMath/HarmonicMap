# STATEMENT_PLAN — smooth `th:main`, case n = 4

Status (2026-12-13): `HarmonicMap/Defs/*.lean` and `HarmonicMap/Statement.lean` written; all
proofs `sorry`; `lake build` green (the only warnings are the three `declaration uses 'sorry'`).
Pin: Lean `v4.36.0`, Mathlib `v4.36.0` = `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
**`Statement.lean` is approved and FROZEN**: `link_of_homogeneous`, `link_classification_d3`,
`main_n4`, and (approved 2026-12-16) `link_classification_d4`, `main_n5`, together with the
`HarmonicMap/Defs/` definitions they use. These five are proved (2026-12-17). Also FROZEN
(approved as stated and proved 2026-12-17): `radial_projection_satisfies_hypotheses`, the
non-vacuity certificate for the headline hypotheses (square `A`, `4 ≤ n ≤ 7`; smooth converse of
`th:main` (1)). Also FROZEN (approved as stated 2026-12-17):
`link_classification_d5` (`pr:five`) and `main_n6`. Both are proved (2026-12-17): `#print axioms main_n6` reports only `propext`,
`Classical.choice`, `Quot.sound`. Proofs may change, statements may not.

Also FROZEN (approved as stated 2026-12-22, commit `877c543`): `link_classification_d6_high` (`pr:high`, `k ≥ 7`), `main_n7_high` (`th:main` case 2,
`n = 7`) and `radial_isometry_satisfies_hypotheses` (the converse for `O : ℝ⁷ → ℝ^{k+1}`), together with the definitions in
`HarmonicMap/Defs/SixSphere*.lean`. All three are proved (2026-12-25): `#print axioms` reports only `propext`, `Classical.choice`,
`Quot.sound`. The chapter lemmas in `HarmonicMap/SixSphere/` are intermediate and are not frozen. See `PART2_PLAN.md`.

Also FROZEN (approved as stated 2026-12-30, commit `12d0489`): `link_classification_d6_self` (`pr:self`), `main_n7_self` (`th:main` case 1, `n = 7`,
`k = 6`), `main_n7` (`n = 7`, `k ≥ 6`), and `th_main_smooth` in `HarmonicMap/MainTheorem.lean` (all cases `4 ≤ n = k + 1 ≤ 7` and `n = 7 ≤ k`, both
directions). All four are proved: `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. The definitions they use were already
frozen. The definitions in `HarmonicMap/Defs/Self*.lean` and the lemma `IsStableTangentMap.congr` are intermediate and are not frozen.

Inventory for d = 5 (2026-12-17; main.tex I.3–I.5, lines 437–831):

* Covered at d = k = 5 (checked in Lean): `7(c − s) ≤ E − 5c`, `0 ≤ 20c − 3E`, eq:conformal, eq:stress, Cauchy–Schwarz for H
  on families, scalar Parseval, second moments, the equality case.
* Missing, I.3: frames diagonalizing A (Mathlib has `LinearMap.singularValues` and `eigenvectorBasis`, no full SVD; an eigenbasis
  `b_i` of `A Aᵗ` with the directions `Aᵗ b_i` may be enough); eq:single as an inequality for one `b`; lem:gram; the case
  0 < r ≤ 1/80; eq:reserve.
* Missing, I.4: lem:moment. Only finitely many matrix elements of multiplication by `x` (degree ≤ 4, transverse degree ≤ 2) are
  used; they can be computed from fourth moments (`∫x⁴ = 1/16`, `∫x²ξ_i² = 1/48`), which avoids the basis `Y_l` and keeps the
  constants. Fourth moments are not on disk. Coarser bounds will not do: the box test closes with a margin of a few percent.
* Missing, I.5: the partial-sum inequality for square roots, soundness of the rational root bounds, eq:etaaxis, and the theorem
  that the box check implies the exclusion. The check itself is ported in `.blueprint/hints/five_sphere_box_check.lean`: same counts
  as the paper; `decide +kernel` works (22 s for 50 boxes, standard axioms only) but needs integer arithmetic to be practical.
* Possibly not needed: `a_i > 0` (main.tex l.468–470); the argument seems to use only `a_i ≥ 0` (if `a_1 = 0` then `σ_1 = 0`).

Proof of the link inequality in `lem:model` without the Bochner formula (`Sphere/TangentField.lean`; used in
`Model/RadialProjection.lean`): for smooth `W` on `S^d` with `W · ξ = 0` split `W = c + W₁ + W₂` (mean, first harmonic, rest).
The spectral gap gives `∫|dW|² ≥ d‖W₁‖² + 2(d+1)‖W₂‖²`; testing `W · ξ = 0` against `c · ξ` gives
`|c|² ≤ d‖W₂‖²`; hence `∫|dW|² ≥ 2∫|W|²` for `d ≥ 3`, and `H(W) ≥ (h + 2 - d)∫|W|² ≥ 0`.

Files:

| File | Contents |
|---|---|
| `HarmonicMap/Defs/Calculus.lean` | `gradNormSq`, `homExt`, `IsHarmonicMapOn` |
| `HarmonicMap/Defs/Sphere.lean` | `sphereMeasure` (normalized surface measure) |
| `HarmonicMap/Defs/TangentMap.lean` | `IsAdmissibleVariation`, `secondVariation`, `IsSmoothTangentMap`, `IsStableTangentMap` |
| `HarmonicMap/Defs/Link.lean` | `hShift`, `shiftedJacobiForm`, `IsLinkVariation`, `IsSmoothLink`, `IsStableLink` |
| `HarmonicMap/Statement.lean` | `main_n4`, `link_of_homogeneous`, `link_classification_d3`, `link_classification_d4`, `main_n5`, `link_classification_d5`, `main_n6`, `radial_projection_satisfies_hypotheses` |

All files use the Lean module system (`module` / `public import` / `@[expose] public section`)
like Mathlib, so definition bodies stay unfoldable downstream. `lakefile.toml` now sets
`weak.linter.style.header = false` because no LICENSE/copyright header has been chosen yet.

## 1. Encoding decisions

1. **Spaces.** `ℝ^m = EuclideanSpace ℝ (Fin m)`; `S^k = Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1`
   (main.tex l.111). The source sphere of a link is `sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1`.
2. **Total functions, junk ignored.** `U` and links `u` are total functions on the ambient space.
   No definition reads `U 0`; link definitions read `u` only on the unit sphere (and `homExt u`
   off the origin).
3. **Extrinsic calculus on `S^d`** (CLAUDE.md). A function `u` on `S^d` is identified with
   `homExt u x = u (‖x‖⁻¹ • x)`. Smoothness of `u` on `S^d` := `ContDiffOn ℝ ∞ (homExt u) {0}ᶜ`;
   `du`, `|∇u|²`, `Δu` := ambient `fderiv`, `gradNormSq`, Mathlib `Δ` of `homExt u`, at `ξ ∈ S^d`.
   By the polar formula `Δ = ∂ᵣ² + (d/r)∂ᵣ + r⁻²Δ_{S^d}` these equal the intrinsic objects at `r = 1`
   (that identity is *not* needed to state anything; it is needed later for spherical harmonics).
4. **Smoothness** is `C^∞` = `ContDiff(On) ℝ ∞` with `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)` (not `ω`, which
   is analyticity in current Mathlib).
5. **`|∇f|²`** = `gradNormSq f x = ∑ i, ‖fderiv ℝ f x (stdOrthonormalBasis ℝ E i)‖ ^ 2` (Mathlib has
   no Hilbert–Schmidt norm; this mirrors `InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis`).
   Basis independence is a to-do lemma (§4).
6. **Laplacian** = Mathlib's `Laplacian.laplacian` (`Δ`, instance `InnerProductSpace.instLaplacian`),
   which is `∑ᵢ ∂ᵢ²` = `div ∇` — the non-positive convention of main.tex l.115.
7. **Normalized measure** on `S^d`: `sphereMeasure E = (volume.toSphere univ)⁻¹ • volume.toSphere`
   (Mathlib polar coordinates, `MeasureTheory.Measure.toSphere`).
8. **Conclusion form**: `∃ A : Matrix (Fin (k+1)) (Fin n) ℝ, Aᵀ * A = 1 ∧ …` with
   `Matrix.toEuclideanLin A` as the linear map (CLAUDE.md). For square `A`,
   `Aᵀ * A = 1 ↔ A ∈ Matrix.orthogonalGroup _ ℝ` is `Matrix.mem_orthogonalGroup_iff'`.
9. **Nonconstancy** is a separate hypothesis in positive form: `∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y`
   (links: two points of `S^d` with different values).

## 2. Definition ↔ main.tex map

| Lean (file:line) | main.tex | Meaning / notes |
|---|---|---|
| `gradNormSq` (Defs/Calculus.lean:34) | l.116, l.126 (`|∇U|²`), l.243 (`|∇u| = |du|`), l.162 (`|dW|²`) | `∑ᵢ ‖Df(x)eᵢ‖²` |
| `homExt` (Defs/Calculus.lean:39) | l.158 (`U(x) = u(x/|x|)`); CLAUDE.md extrinsic convention | degree-0 extension |
| `IsHarmonicMapOn` (Defs/Calculus.lean:44) | l.116; `eq:link` l.238 | `ΔU + |∇U|² U = 0` pointwise on a set |
| `IsAdmissibleVariation` (Defs/TangentMap.lean:35) | l.122–123; CLAUDE.md Scope | smooth, compact support in `ℝⁿ\{0}`, `U·Ψ = 0` |
| `secondVariation` (Defs/TangentMap.lean:41) | l.124–126 (`Q_U`) | `∫ (|∇Ψ|² − |∇U|²|Ψ|²)`, Lebesgue measure |
| `IsSmoothTangentMap` (Defs/TangentMap.lean:47) | l.96–98, l.106–107, l.111 | smooth off 0, `S^k`-valued, `U(λx) = U(x)` |
| `IsStableTangentMap` (Defs/TangentMap.lean:59) | `th:main` hypotheses l.96–98, l.116, l.122–127 | + harmonic off 0 + `Q_U ≥ 0` |
| `sphereMeasure` (Defs/Sphere.lean:28) | l.172, l.244 ("normalize the area of `S^d` to one") | normalized `volume.toSphere` |
| `hShift` (Defs/Link.lean:31) | l.163, l.238 | `h = (d−1)²/4` |
| `shiftedJacobiForm` (Defs/Link.lean:44) | `H(W)`: l.162, l.239; `Q(W) = H(W) − h‖W‖²`: l.287 | `shiftedJacobiForm (hShift d) u W = H(W)`, `shiftedJacobiForm 0 u W = Q(W)` |
| `IsLinkVariation` (Defs/Link.lean:49) | l.242 ("every smooth field W along u perpendicular to u") | |
| `IsSmoothLink` (Defs/Link.lean:56) | "smooth link", `pr:low` l.405; `u : S^d → S^k` l.235 | |
| `IsStableLink` (Defs/Link.lean:66) | `eq:link` l.236–241 | smooth link + harmonic + `H ≥ 0` |
| `main_n4` (Statement.lean:26) | `th:main` (1), l.100–101, with n = 4 | smooth version |
| `link_of_homogeneous` (Statement.lean:36) | `pr:link`, smooth half, l.258–271 | link := `U` itself (only sphere values matter) |
| `link_classification_d3` (Statement.lean:44) | `pr:low`, d = k = 3, l.405–410 | |

## 3. Deliberate deviations from main.tex (please confirm)

1. **Scope (CLAUDE.md):** no `W^{1,2}`, no stationarity, no regularity input; `U` smooth on
   `ℝⁿ\{0}`; harmonic equation pointwise off 0 instead of distributional on `ℝⁿ`.
2. **Stability tests** are smooth `Ψ` with compact support in `ℝⁿ\{0}` (paper: bounded compactly
   supported `W^{1,2}` on `ℝⁿ`). Fewer tests ⇒ weaker hypothesis ⇒ formally *stronger* theorem; the
   proof route (`pr:link` smooth half) only uses tests `η(r)W(ξ)` with `η ∈ C_c^∞(0,∞)`.
   `U·Ψ = 0` is required at every `x`, which is automatic at `x = 0` because `Ψ` vanishes near 0.
3. **"O ∈ O(n)"** is written `Aᵀ * A = 1` (equivalent for square matrices, see §1.8).
4. **Link equation** is the extrinsic form `Δ(homExt u) + |∇ homExt u|² u = 0` on `S^d`
   (= `IsHarmonicMapOn (homExt u) (sphere 0 1)`), per CLAUDE.md.
5. **`link_of_homogeneous`** takes the link to be `U` itself. In this encoding the smoothness and
   harmonic parts are immediate (`homExt U = U` off 0 by homogeneity); the content is the
   radial Hardy / separation-of-variables argument for `H ≥ 0`.
6. `IsStableLink` holds for *every* `d`; no `d ≥ 3` hypothesis is built in (`link_of_homogeneous`
   is true for all `d`, since the radial identity holds for all `d`).

## 4. Sanity checks done (scratch only, nothing committed)

- `lake build`: green; only the three `sorry` warnings.
- **Glue check:** `main_n4` was proved in a scratch file from `link_of_homogeneous` and
  `link_classification_d3` (~15 lines: rescale by `‖x‖⁻¹`, pass nonconstancy to the sphere).
  `#print axioms main_n4` currently: `[propext, sorryAx, Classical.choice, Quot.sound]`.
  The glue proof was not added to `Statement.lean` because all proofs were to stay `sorry`.
- `homExt u ξ = u ξ` for `ξ ∈ S^d` by `simp`; `hShift 3 = 1`, `hShift 6 − 6 = 1/4` by `norm_num`
  (main.tex l.166–167, l.321).
- **Expressiveness:** the same definitions state, and Lean accepts, smooth `th:main` (1) for all
  `3 ≤ k ≤ 6`, `th:main` (2) (`n = 7`, `k ≥ 7`, `A : Matrix (Fin (k+1)) (Fin 7) ℝ`), and
  `pr:high` at link level.
- **Non-vacuity (by hand, not formalized):** `U(x) = x/|x|` satisfies `IsStableTangentMap 4 3`
  (`ΔU = −3x/|x|³`, `|∇U|² = 3/|x|²`; stability by `lem:model`, first Jacobi eigenvalue
  `2 − d = −1 = −h`). Formalizing this is the optional converse direction.

## 5. What is still missing

### For `link_of_homogeneous` (smooth half of `pr:link`)
1. `homExt U = U` on `{0}ᶜ`; transfer of `ContDiffOn`, `fderiv`, `Δ` to `homExt U` (trivial; local
   `EventuallyEq` + `laplacian_congr_nhds`).
2. Scaling: `gradNormSq U (r • ξ) = r⁻² gradNormSq U ξ`; radial derivative of a degree-0 map vanishes
   (`HasFDerivAt.apply_self_eq_smul_of_homogeneous`, degree 0).
3. Test field `Ψ(x) = η(‖x‖) • homExt W x`, `η ∈ C_c^∞(0,∞)`: admissible (smooth off 0, compact
   support away from 0, `⊥ U`), and `|∇Ψ|²(rξ) = η'(r)² |W ξ|² + r⁻² η(r)² |dW(ξ)|²` (cross term 0).
4. **Polar integration** `∫_{ℝⁿ} f = |B| n ∫₀^∞ r^{n−1} ∫_{S^d} f(rξ) dσ dr` from
   `Measure.measurePreserving_homeomorphUnitSphereProd` + `MeasureTheory.integral_prod`.
   Mathlib only packages the radial case (`integral_fun_norm_addHaar`). The general lemma exists
   in DG (`MeasureTheory.integral_polar`, `integral_ioiPow`; same pin) — copy it (S, REUSE §2.1).
   An open Mathlib PR (#43904) adds the `lintegral` form.
5. **Sharpness of the radial Hardy constant**: for every `c > h` there is a smooth `η`, compactly
   supported and vanishing near 0, with `∫ r^d η'² < c ∫ r^{d−2} η²`. This is exactly TauCeti's
   `exists_smooth_radialHardy_weighted_lt` with `m = d − 2` (REUSE §2.7; copy, S–M). It needs
   `m : ℕ`, i.e. **`d ≥ 2`** — see the open question below.
6. Conclusion: from `Q_U(ηW) ≥ 0`, `a ∫|W|² + b (H(W) − h ∫|W|²) ≥ 0` with `a < c b`, `b > 0`, so
   `H(W) ≥ −(c − h) ∫|W|²` for every `c > h`; hence `H(W) ≥ 0`. Elementary (S).

**Decision (2026-12-13): keep all `d`.** `link_of_homogeneous` stays stated for every `d` (no
`2 ≤ d` hypothesis). Proof plan: TauCeti's sharpness lemma (`m = d − 2`) for `d ≥ 2`; the cases
`d ∈ {0, 1}` by our own log-substitution `g(t) = e^{(d−1)t/2} η(e^t)`, `g = χ(t/L)`
(main.tex l.267–271), cost S. That uniform argument could also replace the TauCeti lemma entirely.

### For `link_classification_d3` (`pr:low`, d = 3)
7. **Integration by parts on `S^d`** in the extrinsic encoding:
   `∫ ⟨d f, d g⟩ = −∫ f Δ(homExt g)` for smooth `f, g` on `S^d`. Not in Mathlib (only boxes and
   whole-space IBP). Plan: derive from `integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`
   on `ℝ^{d+1}` with a radial cutoff + item 4 (M).
8. **Spectral input `eq:defect`** (main.tex l.324–350): spherical harmonics `Π_j`, `λ_j = j(j+d−1)`,
   Parseval for `u` and `∇u`. For d = 3 the minimal input is the gap inequality
   `∫|∇g|² ≥ 2(d+1) ∫ g²` for smooth `g ⊥ {1, ξ₁, …, ξ_{d+1}}` (plus `λ₁ = d` on linear functions).
   This is the largest missing block (M–L). Sub-items:
   - Fischer/harmonic decomposition of homogeneous polynomials and L² completeness of restricted
     harmonic polynomials: **TauCeti** (`fischerEquiv`, `harmonicSphereRestriction`,
     `eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero`; REUSE §2.7, port M–L);
   - still missing everywhere: `Δ(|x|^{2a} P_j)` (l.331) / eigenvalue `Δ_S Y = −j(j+d−1)Y`,
     orthogonality of different degrees (needs IBP, item 7), Parseval for `∇u`.
9. **Sphere moments / rotation invariance**: `∫ ξᵢ ξⱼ dσ = δᵢⱼ/(d+1)`, `∫ ξᵢ dσ = 0`; needs
   `toSphere` invariance under `LinearIsometryEquiv`: copy lean-spherical
   `map_unitSurfaceMeasure_linearIsometry` (S, REUSE §2.2); the moments themselves are missing (S).
10. **`eq:all`** (`lem:pairs`, l.373) for `k = d`: algebra over an orthonormal target basis using
    `Q(K_b u, V) = 0` (item 7 + `Δ(K u) = K Δu`, `K` skew), `∫|dy|² = ∫|∇u|² y²` for `y = b·u`
    (item 7 + harmonic equation), `∫ Pb·K_b u = B − (b·ū)²`. Gives `0 ≤ H(W) ≤ 3c − E` for d = 3.
    Missing; elementary given item 7 (M).
11. **Equality case** (l.351–354): `u = ū + Aξ` and `|u| = 1` on `S^d` ⇒ `Aᵀū = 0`, `AᵀA = cI`;
    then `|∇u|² = dc`, `∫ |∇u|² u = 0` ⇒ `ū = 0` ⇒ `AᵀA = I`. Also `c > 0` for nonconstant `u`.
    Finite-dimensional linear algebra + item 9 (S–M).
12. `gradNormSq` basis independence (`∑ᵢ ‖T eᵢ‖²` is the same for every orthonormal basis), used
    for coordinate computations and rotations. `gradNormSq f x` is the same `stdOrthonormalBasis`
    sum as DG's `ContinuousLinearMap.hilbertSchmidtInner (Df) (Df)`, so copying
    `hilbertSchmidtInner_eq_sum` + a one-line bridge settles it (S, REUSE §2.1).
    DG's `ContDiffAt.laplacian_norm_sq` then gives `⟨u, Δu⟩ = −|∇u|²` for sphere-valued `u`.

### For `main_n4`
13. Glue only (verified in scratch, §4).

### Not needed for the n = 4 headline (later headlines)
`lem:model` (Bochner, `Ric = (d−1)g` on `S^d`) is used for the converse; `eq:conformal`,
`eq:stress` (stress–energy tensor) for d = 4, 5, 6; Part II/III finite rational checks.
