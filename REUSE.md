# REUSE.md — existing Lean code for the HarmonicMap project

Survey date: 2026-12-13. Our pin: Lean `v4.36.0`, Mathlib tag `v4.36.0` =
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (2026-11-16).

Method:
- **Mathlib (local):** grep of `.lake/packages/mathlib` at the pin. Every Mathlib name below was
  checked there.
- **Mathlib (online):** Loogle queries, e.g. `Laplacian.laplacian`, `homeomorphUnitSphereProd`,
  `"gegenbauer"`, `"hardy"`, `"ricci"`, `"harmonicMap"`, `"hilbertSchmidt"`,
  `LinearIsometry, Matrix.transpose`, `MeasureTheory.Measure.toSphere, LinearIsometryEquiv`.
- **External projects:** GitHub repository search, then shallow clones and local grep.
  - grep.app is behind a bot wall, and GitHub code search needs authentication; neither was used.
  - For the four repos we may copy from (DG, lean-spherical, pharmonicpoly, spherical-kissing) I re-checked the SHA, toolchain, Mathlib rev, LICENSE and the cited declarations myself. The other entries come from the survey agent's report.
- **Open Mathlib PRs and Zulip:** GitHub API + Zulip web-public endpoint; see §3. The TauCeti project (§2.7) was found this way.

Recommendation key:
- **use**: already a dependency (Mathlib).
- **copy**: copy-and-port with an attribution comment.
- **ref**: mathematical reference only.
- **skip**: not useful.

Porting cost: S < 1 day, M = days, L = weeks.

## 0. Summary by ingredient

| # | Ingredient | Best existing source | Action | Cost |
|---|---|---|---|---|
| 1 | Integration on `S^d`, polar coordinates | Mathlib `Measure.toSphere`, `measurePreserving_homeomorphUnitSphereProd`; DG `MeasureTheory.integral_polar`; lean-spherical `map_unitSurfaceMeasure_linearIsometry`; open PR #43904; TauCeti `integral_eq_integral_toSphere_integral_Ioi` | use + copy | S |
| 2 | Euclidean Laplacian; polar decomposition | Mathlib `Laplacian.laplacian`, `HarmonicAt`; DG `ContDiffAt.laplacian_norm_sq`, `ContDiffAt.laplacian_fun_smul`, `LinearIsometryEquiv.laplacian_comp`, `fderiv_normalize_apply`; open PR #43604 `laplacian_comp_smul` (dilations). The polar decomposition itself exists nowhere. | use + copy; build polar formula | S (+M) |
| 3 | Spherical harmonics, `Π_j`, `λ_j = j(j+d−1)`, Parseval | **Partial: TauCeti** (`harmonicSphereRestriction`, L² density/completeness of restricted harmonic polynomials). Missing everywhere: `Δ_S Y = −j(j+d−1)Y`, orthogonality of degrees, `Π_j`, Parseval for `∇u`. arxiv-2312-09962 is private/obfuscated. | port TauCeti + build rest | M–L |
| 4 | Homogeneous harmonic polynomials, Legendre/Gegenbauer | Mathlib `MvPolynomial.IsHomogeneous`, `homogeneousComponent`, `IsHomogeneous.sum_X_mul_pderiv`, `Polynomial.shiftedLegendre`; **TauCeti** `MvPolynomial.harmonicSubmodule`, `fischerEquiv` (Fischer decomposition), `laplacian_eval_euclidean`; pharmonicpoly `MvPolyLaplacian`, `GradientEuler`; spherical-kissing `Spherical.P` (Gegenbauer) | use + copy | S–M |
| 5 | Divergence theorem / IBP on spheres | Mathlib only on boxes and on all of `ℝⁿ`; DG has the **intrinsic** manifold version | build (extrinsic, via polar coords) | M |
| 6 | Bochner, `Ric = (d−1)g` on `S^d` | DG `ricciTensor_roundSphere`, `bochner_polarised_pointwise` (intrinsic, chart-based) | ref; not needed for n = 4 | (L to bridge) |
| 7 | 1-D Hardy `∫ r^d η'² ≥ h ∫ r^{d−2} η²` | **TauCeti** `radialHardy_weighted` (inequality) and **`exists_smooth_radialHardy_weighted_lt`** (sharpness with smooth tests vanishing near 0 — exactly the step `link_of_homogeneous` needs, for `d ≥ 2`) | copy | S–M |
| 8 | `O(n)`, isometries `ℝ⁷ → ℝ^{k+1}` | Mathlib `Matrix.orthogonalGroup`, `mem_orthogonalGroup_iff'`, `Matrix.toEuclideanLin`, `LinearIsometry`, `LinearMap.singularValues` | use | — (glue S) |
| 9 | Harmonic maps into spheres, stress–energy | **nothing smooth/sphere-target**. BrookWW repos are `W^{1,2}` only and unlicensed | build | M |

## 1. Mathlib (dependency — **use**)

URL https://github.com/leanprover-community/mathlib4 @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
Apache-2.0, Lean v4.36.0. Mathlib uses the module system; our files do too
(`module` / `public import` / `@[expose] public section`).

### 1.1 Integration on `S^d`, polar coordinates
`Mathlib/MeasureTheory/Constructions/HaarToSphere.lean`:
- `MeasureTheory.Measure.toSphere` — **used** in `HarmonicMap.sphereMeasure`.
- Mass and basic properties: `toSphere_apply'`, `toSphere_apply_univ` (`= dim E * μ (ball 0 1)`), `toSphere_real_apply_univ`, `toSphere_ne_zero`.
- Instances: `IsFiniteMeasure μ.toSphere`, `toSphere.instIsOpenPosMeasure` (a.e. equality implies equality for continuous functions).
- Radial measure: `Measure.volumeIoiPow`, `volumeIoiPow_apply_Iio`.
- `Measure.measurePreserving_homeomorphUnitSphereProd` (μ ≅ `toSphere ⊗ r^{dim−1} dr`) — the polar change of variables.
- Radial functions only: `integral_fun_norm_addHaar`, `integrable_fun_norm_addHaar`, `integrableOn_fun_norm_addHaar`.

Other files:
- `Mathlib/Analysis/Normed/Module/Ball/RadialEquiv.lean`: `homeomorphUnitSphereProd` and its `_apply_fst_coe`, `_apply_snd_coe`, `_symm_apply_coe` lemmas.
- Fubini: `MeasureTheory.integral_prod`.
- `MeasureTheory.Measure.Haar.InnerProductSpace`: `LinearIsometryEquiv.measurePreserving` (O(n)-invariance of `volume`).
- `measureSpaceOfInnerProductSpace` (in `Haar/OfBasis.lean`) supplies `volume` on `EuclideanSpace`.
- Ball volumes: `EuclideanSpace.volume_ball`, `InnerProductSpace.volume_ball` (`Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean`).
- `IsRadial` (`Mathlib/Analysis/Normed/Group/RadialFunction.lean`).

**Gaps:**
- polar integration for non-radial `f` (copy from DG, §2.1);
- `toSphere` invariance under `O(n)` (copy from lean-spherical, §2.2);
- sphere moments `∫ ξᵢξⱼ = δᵢⱼ/(d+1)`.

### 1.2 Laplacian, harmonic functions, homogeneity
- `Mathlib/Analysis/Distribution/DerivNotation.lean`: class `Laplacian`, notation `Δ` (`open scoped Laplacian`).
- `Mathlib/Analysis/InnerProductSpace/Laplacian.lean`:
  - Definition: `InnerProductSpace.instLaplacian` (`Δ = div ∇`), `laplacianWithin`.
  - Basis formulas: `laplacian_eq_iteratedFDeriv_orthonormalBasis`, `laplacian_eq_iteratedFDeriv_stdOrthonormalBasis`.
  - Algebra: `laplacian_congr_nhds`, `ContDiffAt.laplacian_add` / `_sub`, `laplacian_smul`, `laplacian_neg`, `laplacian_const`.
  - Composition with linear maps: `ContDiffAt.laplacian_CLM_comp_left`, `laplacian_CLE_comp_left`.
  - **Used** in `IsHarmonicMapOn`.
- `Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean`: `InnerProductSpace.HarmonicAt`, `HarmonicOnNhd`, `.add`/`.sub`/`.comp_CLM`.
- Euler's theorem for homogeneous functions (`Mathlib/Analysis/Calculus/LineDeriv/Basic.lean`): `HasFDerivAt.apply_self_eq_smul_of_homogeneous`, `HasFDerivAt.apply_self_eq_nsmul_of_homogeneous`, `HasFDerivAt.apply_self_eq_smul_of_eventuallyEq`. With degree 0 this shows that the radial derivative of `homExt u` vanishes.

**Gaps:**
- product/chain rules for `Δ` (copy from DG, §2.1);
- `Δ` in polar form;
- `Δ(|x|^{2a} P_j)` (main.tex l.331).

### 1.3 Spherical harmonics / spectral tools (generic only)
- `HilbertBasis`, `HilbertBasis.hasSum_repr`, `HilbertBasis.dense_span` (`Mathlib/Analysis/InnerProductSpace/l2Space.lean`).
- `fourierBasis` on `AddCircle` (`Mathlib/Analysis/Fourier/AddCircle.lean`) — a template for a Parseval API.
- Stone–Weierstrass: `ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints` (`Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean`).
- `ContinuousMap.toLp_denseRange` (`Mathlib/MeasureTheory/Function/ContinuousMapDense.lean`).
- Finite-dimensional spectral theorem: `LinearMap.IsSymmetric.eigenvectorBasis` (`Mathlib/Analysis/InnerProductSpace/Spectrum.lean`).

There is no spherical harmonic, no `Π_j`, and no eigenvalue `j(j+d−1)`.

### 1.4 Polynomials
- `MvPolynomial.IsHomogeneous`, `MvPolynomial.homogeneousComponent`, `MvPolynomial.sum_homogeneousComponent` (`Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`).
- `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv` (Euler identity, `Mathlib/RingTheory/MvPolynomial/EulerIdentity.lean`).
- `Polynomial.shiftedLegendre` and its lemmas (`Mathlib/RingTheory/Polynomial/ShiftedLegendre.lean`).
- `Polynomial.Chebyshev.T`/`U` (`Mathlib/RingTheory/Polynomial/Chebyshev.lean`).

There are no Gegenbauer polynomials, no zonal harmonics, no Funk–Hecke, and no harmonic polynomials.

### 1.5 Divergence / integration by parts
- Divergence theorem on boxes only: `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` and variants, `integral2_divergence_prod_of_hasFDerivAt` (`Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean`).
- Whole-space IBP (`Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`): `integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`, `integral_bilinear_fderiv_right_eq_neg_left_of_integrable`, `integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`.
- 1-D: `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `MeasureTheory.integral_mul_deriv_eq_deriv_mul` (`IntegralEqImproper.lean`).

There is no IBP on spheres or manifolds. Plan: obtain sphere IBP by applying whole-space IBP to `η(|x|)·homExt f` and splitting with polar coordinates.

### 1.6 Riemannian geometry
- `Bundle.RiemannianMetric`, `IsRiemannianManifold` (`Mathlib/Geometry/Manifold/Riemannian/Basic.lean`).
- `CovariantDerivative`, `CovariantDerivative.IsLeviCivitaConnection`, `CovariantDerivative.leviCivitaConnection` (`Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean`).

There is no curvature, no Ricci tensor, no Bochner formula, and no Laplace–Beltrami operator. **skip** for now: `lem:model` will be done extrinsically, and it is needed only for the converse.

### 1.7 Hardy inequality (pieces only)
- `MeasureTheory.integral_comp_exp` (`∫ eˣ g(eˣ) = ∫_{Ioi 0} g`), `MeasureTheory.integral_comp_exp_Ioi`, `integral_Ioi_of_hasDerivAt_of_tendsto` (`Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean`).
- `ContDiffBump` (`Mathlib/Analysis/Calculus/BumpFunction/Basic.lean`), `HasCompactSupport`.

There is no Hardy inequality anywhere in Mathlib; Loogle `"hardy"` finds only `hardyZ`.

### 1.8 Orthogonal group, isometries, matrices
- `Matrix.orthogonalGroup` (abbrev of `unitaryGroup`), `Matrix.mem_orthogonalGroup_iff` (`A * Aᵀ = 1`), `Matrix.mem_orthogonalGroup_iff'` (`Aᵀ * A = 1`) (`Mathlib/LinearAlgebra/UnitaryGroup.lean`).
- `Matrix.toEuclideanLin` (`Mathlib/Analysis/InnerProductSpace/PiL2.lean:1224`) — **used** in the conclusions.
- `Matrix.toEuclideanCLM` (`Mathlib/Analysis/CStarAlgebra/Matrix.lean`).
- `Matrix.toEuclideanLin_conjTranspose_eq_adjoint` (`Adjoint.lean`).
- `LinearIsometry`, `LinearIsometryEquiv`, `LinearIsometry.toLinearIsometryEquiv` (`Mathlib/Analysis/Normed/Module/FiniteDimension.lean`), `LinearIsometry.extend` (`PiL2.lean`).
- Singular values for "singular vector bases" (`pr:low` d = 4): `LinearMap.singularValues`, `sq_singularValues_fin`, `hasEigenvalue_adjoint_comp_self_sq_singularValues` (`Mathlib/Analysis/InnerProductSpace/SingularValues.lean`).

**Gap:** `Aᵀ * A = 1 ↔` "`toEuclideanLin A` is an isometry". Loogle found nothing (S).

### 1.9 Out of scope (recorded only)
- `TemperedDistribution.MemSobolev`, Bessel potential spaces (`Mathlib/Analysis/Distribution/Sobolev.lean`).
- No harmonic maps, energy functionals, or second variations in Mathlib.
- No Hilbert–Schmidt norm in Mathlib (Loogle `"hilbertSchmidt"`: 0 hits). That is why `HarmonicMap.gradNormSq` is defined directly; see §2.1 for the DG bridge.

## 2. External projects

### 2.1 qinz1yang/differential-geometry ("DG") — **copy (S)**, the main external source
- https://github.com/qinz1yang/differential-geometry @ `260d78bde1734eea2c25ed8b015c254d680f481f` (2026-12-11).
- **Apache-2.0** (LICENSE). Lean v4.36.0, Mathlib `fc4f59e5…` — **identical to our pin**. Module system. Sorry-free by grep (`sorry` only in comments).
- Size: ~27k `.lean` files. **Do not add it as a Lake dependency** (no cache, enormous build). Copy individual files.

Declarations to copy:

| Declaration(s) | File | Imports | Use |
|---|---|---|---|
| `MeasureTheory.lintegral_polar_prod`, `lintegral_polar`, `integral_polar_prod`, `integrable_polar_prod`, `integral_polar`, `integrable_ioiPow_iff`, `integral_ioiPow`, `integral_ioiPow_set`, `setIntegral_polar`, `setLIntegral_polar`, `setLIntegral_inter_ball_polar` | `DifferentialGeometry/Analysis/Integration/Measure/Polar/Evaluation.lean` (229 lines) | Mathlib only | polar integration in `link_of_homogeneous` and sphere IBP |
| `ContinuousLinearMap.hilbertSchmidtInner` (`= ∑ i, ⟪A eᵢ, C eᵢ⟫` over `stdOrthonormalBasis`), `hilbertSchmidtInner_eq_sum` (any orthonormal basis), `_comm`, `_congr`, `continuous_hilbertSchmidtInner` | `DifferentialGeometry/Analysis/InnerProductSpace/HilbertSchmidt.lean` (555 lines) | Mathlib only | Our `gradNormSq f x` is **the same sum**: `gradNormSq f x = (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)` closes by `simp [gradNormSq, hilbertSchmidtInner]` (checked in scratch against a verbatim copy of DG's definition). This gives basis independence (STATEMENT_PLAN §5 item 12). |
| `ContDiffAt.laplacian_norm_sq` (`Δ‖f‖² = 2⟪f, Δf⟫ + 2 HS(Df,Df)`, which gives `⟨u, Δu⟩ = −|∇u|²` when `|u| = 1`), `InnerProductSpace.laplacian_norm_sq`, `ContDiffAt.laplacian_fun_smul`, `LinearIsometryEquiv.laplacian_comp`, `ContDiffAt.laplacian_comp`, `ContDiffAt.laplacian_fderiv`, `tsupport_laplacian_subset` | `DifferentialGeometry/Analysis/InnerProductSpace/Laplacian.lean` (383 lines) | HilbertSchmidt.lean + `Analysis/Calculus/IteratedDerivative/DirectionalJets.lean` (505 lines, Mathlib only) | Laplacian calculus for links |
| `DifferentialGeometry.Analysis.fderiv_normalize_apply` (`D(x/|x|)v = |x|⁻¹v − |x|⁻³⟪x,v⟫x`) | `DifferentialGeometry/Analysis/InnerProductSpace/Radial.lean` (75 lines) | — | derivatives of `homExt` |

Reference only (intrinsic manifold framework `SmoothRiemannianMetric` / `riemannianVolumeMeasure`; bridging it to `toSphere` would cost L):
- `…Sphere.Round.ricciTensor_roundSphere` (`Ric = (n−1)g`).
- `…Elliptic.Regularity.Bochner.bochner_polarised_pointwise`.
- `…Elliptic.lichnerowicz_eigenvalue_ge_dim_mul_curvature_of_closed`.
- Divergence on manifolds: `…DivergenceTheorem.Global.integral_divergence_eq_zero_of_hasCompactSupport`, `integral_laplacian_eq_zero_of_hasCompactSupport`.
- Green's identities: `…Green.green_first_integral_inner_grad_eq_neg_integral_smul_laplacian`, `green_second_identity_of_hasCompactSupport`.
- Abstract Laplacian eigenbasis on closed manifolds: `…Spectral.Scalar.resolventEigenbasisVec_orthonormal`.

Its `Geometry/HarmonicMap/**` (2-D, `W^{1,p}`) and its Sobolev files are out of scope.

### 2.2 roos-j/lean-spherical — **copy (S)**
- https://github.com/roos-j/lean-spherical @ `f0dde64dcef87118c1d1dc9253e039da8f3f0482` (2026-10-15).
- Apache-2.0. Lean v4.35.0-rc3, Mathlib `c55e6e78…` (one release behind ours). Sorry-free by grep.
- In `LeanSpherical/Auto/RadialFourierTransform.lean` (namespace `Auto.RadialFourierTransform`, Mathlib-only imports):
  - `unitSurfaceMeasure d := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere` (l.117);
  - **`map_unitSurfaceMeasure_linearIsometry`** (l.154): `O(d)`-invariance of `toSphere`. This is the gap in §1.1; needed for sphere moments and for rotating to singular-vector bases;
  - `integral_polar_unitSurfaceMeasure`.

### 2.3 na0b/pharmonicpoly-lean — **copy (S)**
- https://github.com/na0b/pharmonicpoly-lean @ `df7300b4503a05e91ccf27d17867a227b263850b` (2026-11-18).
- Apache-2.0. Lean v4.35.0-rc2, Mathlib `065356127b…`. Only `Challenge.lean` has `sorry`s (statement stubs).
- Declarations (root namespace):
  - `MvPolyLaplacian` (`PHarmonicPoly/MvPolyLaplacian.lean`): Mathlib `Δ` of `eval P` equals `∑ i, eval (pderiv i (pderiv i P))`;
  - `GradientEuler` (`PHarmonicPoly/GradientEuler.lean`): `⟪∇P x, x⟫ = m P x` and the Hessian version, for `P` homogeneous of degree `m ≥ 1`;
  - also `MvPolyHessian`, `MvPolyGradient`, `MvPolyFDerivEuclidean`.
- Use: Laplacian of homogeneous (harmonic) polynomials for the `λ_j` computation (main.tex l.327–332).

### 2.4 RoaminS/spherical-kissing-lean4 — copy only if Gegenbauer is needed (S)
- https://github.com/RoaminS/spherical-kissing-lean4 @ `5b1e787d2c4f15fd6103fecbac16ef9c1af68e29` (2026-12-13).
- Apache-2.0. Same pin as ours. `SphericalCodes/Core.lean` is sorry-free.
- Namespace `Spherical`: `zonal` (three-term recurrence), `P d k t` (normalized Gegenbauer), `normalized`, `gegenbauer_psd`.
- There is no integral orthogonality, no Funk–Hecke, and no Laplacian link. Our route (`Π_j` via homogeneous harmonic polynomials) does not need Gegenbauer polynomials.

### 2.5 shubhamphal/arxiv-2312-09962 — **ref** (M–L to port)
- https://github.com/shubhamphal/arxiv-2312-09962 @ `3667c39fe55ed6886d42f9b005a5b3b787d21baa` (2026-12-03).
- Apache-2.0. Lean v4.35.0-rc2, Mathlib `065356127b…`.
- Single 8,852-line file `Arxiv231209962.lean`, namespace `Arxiv231209962`:
  - public: `isHarmonicOfDegree` (homogeneous + `∑ pderiv² = 0`), `isHarmonicBasis` (L²-orthonormal basis of degree-ℓ harmonics, Hausdorff measure on `S^d`);
  - private, machine-obfuscated: Section 2 "Spherical harmonics, O(d+1) addition kernel, Gegenbauer ODE".
- The private, obfuscated names make extraction expensive. It is still the closest existing code to ingredient 3: proof patterns to consult.

### 2.6 Checked and skipped
| Repo @ commit | License | Why skipped |
|---|---|---|
| Amberlogy/mathlib-harmonic-kit @ `a70f6229a6f52693f7f6995bbae8822d902a52c0` | Apache-2.0 | `HarmonicKit.legP` Legendre (S² only); Lean v4.37.0-rc1 (ahead of pin) |
| BrookWW/LeanStationaryHarmonicMaps @ `bde641f98085e5a0443c10779a6fe519190b6adc` | MIT | `W^{1,2}` stationary maps, monotonicity; Lean v4.30.0-rc2. At most the small radial lemmas `fderiv_norm_apply`, `radialVectorFieldDivergenceFormula` (S) |
| BrookWW/SmallEnergyRegularityStationaryHarmonicMaps @ `2de3923439f56b095c9c66efc89985e590a24818`; BrookWW/StratificationTheoryMinimizingHarmonicMapsFormalization @ `ec9a869bad0457e931523ef5ef6d096d30602b75` | **no license** for new material | `W^{1,2}` / regularity; **do not copy** |
| scottnarmstrong/DeGiorgi @ `4c1b3077d3782b24065184df4ba59501b2e56fc7`; scottnarmstrong/CoarseDeGiorgi @ `200c40c9c55a5e19188739d27466ddffcb2660c4` | Apache-2.0 | weak derivatives / Sobolev (`HasWeakGrad`, `MemW1p`) — out of scope |
| alejandro-soto-franco/EllipticPDE @ `216a5e796a8296878a5fe70b9bb4cfa4d0ea6538` | Apache-2.0 | maximum principles, Lax–Milgram — not on our route |
| fpvandoorn/carleson @ `3778cdb71233370b1f651dbb138ce27e058be476` | Apache-2.0 | no sphere / Laplacian / Parseval content relevant to us; has live `sorry` |
| thefundamentaltheor3m/Sphere-Packing-Lean @ `9cc76ab7daf2fb673bdd8b27802f570042aaa890` | Apache-2.0 | radial Schwartz / Fourier only; Lean v4.37.0-rc1 |
| qinz1yang/SphericalBernstein @ `6ad13778cea6d7b06b9b0caecb19444f421a98f2` | Apache-2.0 | minimal hypersurfaces; Bochner on submanifolds (ref only) |
| richardsondx/lean-geometry-pde @ `1eaefb01bced48c30cf14e32653e5b1085d3890f` | **inconsistent** (LICENSE MIT, headers Apache) | S² coordinates only; would need clarification before copying |
| abenenson/rellich-kondrachov @ `6d40b4ec1ef436cc3fc7e956b388fa444a06709c` | Apache-2.0 | Sobolev on manifolds — out of scope |
| lovely-arora/classical-analysis-lean @ `16d1cc690735e22461bb0bc030975ffd6be7b7f2` | Apache-2.0 | only the discrete Hardy inequality |
| mingfengchen99/strong-spherical-maximal @ `956ca6f5030ee807ffec5d245d2d8063c5d3dde9` | **no license** | has polar lemmas, but **do not copy** (DG covers them) |
| winstonyin/spherical_harmonics @ `7dbe14ff366e6c46cedfe1dacf3dc03127d902e9` | no license | empty template |
| joangorting/zonal-psd-kissing-numbers @ `5c6a1c981f111b8142b23b36990d1d774ad48f08` | MIT | a single finite certificate |

### 2.7 TauCetiProject/TauCeti — **copy (S–M)**, found through Zulip
- https://github.com/TauCetiProject/TauCeti @ `0cbc0c7478bfe63a61e0380dde483d6e9017c1c2` (2026-12-14).
- **Apache-2.0** (GitHub `spdx_id`; file headers "Copyright (c) 2026 The Tau Ceti contributors … Apache 2.0").
- Lean `v4.37.0-rc2`, Mathlib **master** `a7bad5ae42e320dcf36ebf887120108d5239c727` — **newer than our pin**. Expect small API drift when porting. Do not add as a dependency (it would force a Mathlib bump).
- No `sorry` / `native_decide` / `axiom` in the files read. Metadata and the Hardy declarations were re-checked by me; the other entries are from the survey agent.

| Declaration(s) | File | Ingredient / use | Cost |
|---|---|---|---|
| `TauCeti.radialHardy` (`((n−2)/2)² ∫ r^{n−3} f² ≤ ∫ r^{n−1} f'²`, `f` C¹ compactly supported, `n ≥ 3`), `radialHardy_weighted` (weights `r^m`, `r^{m+2}`, constant `((m+1)/2)²`), `radialHardy_weighted_remainder` | `TauCeti/Analysis/Calculus/Hardy/Radial/Basic.lean` (142 lines, Mathlib-only imports) | 7; inequality direction (used in the converse of `pr:link`) | S |
| **`exists_smooth_radialHardy_weighted_lt`**: for `c > ((m+1)/2)²` there is `f` with `ContDiff ℝ ∞ f`, compact support, `f = 0` on `(−∞, ε)`, and `∫ r^{m+2} f'² < c ∫ r^m f²`; also `exists_radialHardy_weighted_lt`, `isGreatest_radialHardy_constant` | `TauCeti/Analysis/Calculus/Hardy/Radial/Sharp.lean` (imports `TauCeti.MeasureTheory.Integral.Dilation`) | 7; with `m = d − 2` this is precisely the sharpness step of `link_of_homogeneous` (main.tex l.267–271) | S–M |
| `TauCeti.integral_eq_integral_toSphere_integral_Ioi`, `integral_eq_integral_Ioi_integral_toSphere`, `lintegral_eq_lintegral_toSphere_lintegral_Ioi`, `integral_eq_mul_integral_Ioi_of_radial`, `integral_inner_coe_toSphere` | `TauCeti/MeasureTheory/Constructions/HaarToSphere.lean` (765 lines, ~5 TauCeti deps) | 1; alternative to DG's `integral_polar` | M |
| `MvPolynomial.laplacian`, `normSq`, `harmonicSubmodule`, `fischerEquiv` (Fischer decomposition `P_{e+2} = H_{e+2} ⊕ r² P_e`), dimension formula | `TauCeti/RingTheory/MvPolynomial/Harmonic.lean` (973 lines) | 4; main.tex l.334–336 | M |
| `harmonicRep` (O(n) acting on `H_d`), `laplacian_linearSubst` | `TauCeti/RingTheory/MvPolynomial/Harmonic/Orthogonal.lean` | 4, 8 | M |
| `sphereEval`, `harmonicSphereRestriction`, `finrank_range_harmonicSphereRestriction_eq_choose_sub`, `topologicalClosure_iSup_map_toLp_harmonicSphereRestriction` (L^p density), `eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero` (L² completeness) | `TauCeti/Analysis/MvPolynomial/Sphere.lean` (534 lines) | 3; completeness half of `eq:defect` | M–L |
| `laplacian_eval_euclidean`, `harmonicOnNhd_eval_euclidean_iff` (polynomial Laplacian ↔ Mathlib `Δ`) | `TauCeti/Analysis/MvPolynomial/Laplacian.lean` | 2, 4 | S |
| `kelvinTransform`, `laplacian_kelvinTransform` | `TauCeti/Analysis/InnerProductSpace/Harmonic/Kelvin.lean` | 2 (not on our route) | — |

Announced on Zulip but not opened (intrinsic manifold framework, reference only): `TauCeti.Manifold.laplaceBeltrami`, `laplaceBeltrami_norm_sq_mgradient` (Bochner), `Manifold.integral_divergence_eq_boundaryFlux`, `integralTopForm_mextDeriv` (Stokes), `legP_mul_legP`, `ballPoissonKernel`, `LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner` (Courant–Fischer).

**Not seen** in TauCeti (tree listing truncated, so not exhaustive): `Δ_S Y = −j(j+d−1) Y`, orthogonality between degrees, projections `Π_j`, Gegenbauer/zonal, Funk–Hecke, harmonic maps / Jacobi operator.

## 3. Open Mathlib PRs and Lean Zulip

Source: GitHub search API + per-PR API; Zulip via the web-public spectator endpoint (live to 2026-12-13) and the static archive (to 2026-02-28). All PRs are Apache-2.0 and **none is merged into our pin** (key names grep to 0 hits locally). PR #43904 and #43604 states/SHAs were re-checked by me; the rest are from the survey agent.

| PR | Title / author | State, last update, head SHA | Key declarations | Ingr. | Action |
|---|---|---|---|---|---|
| **#43904** | polar coordinates for lintegral / t4v1 | open (awaiting-author), 2026-11-05, `ebe9faadce2659f8dcb0c3e077ada4db3807b7b2` | `lintegral_addHaar_eq_lintegral_toSphere_lintegral_Ioi`, `setLIntegral_ball_eq_lintegral_toSphere_lintegral_Ioo` | 1 | copy (S) or take DG/TauCeti Bochner versions; switch names if it lands |
| **#43604** | Laplacian and gradient under a dilation / MetinovAdik | open (merge conflict), 2026-09-28, `c2243b0617d7b95d6ba0082ed38378b15e34ef75` | `InnerProductSpace.laplacian_comp_smul` (`Δ(f(c·)) x = c² Δf(cx)`), `gradient_comp_smul` | 2 | **copy (S, ~20 lines)** — scaling of degree-0 maps |
| #44145 | translations preserve harmonicity | open, 2026-12-02, `961c12a3e87afd327d7a054fa08a118fdd84b851` | `laplacian_comp_add_const`, `harmonicAt_comp_add_const_iff` | 2 | skip |
| #46213 | Schwartz IBP with inner product / mcdoll | open, 2026-12-11, `fa7b37508bc9a5a678dedc57fe30e60d286ad057` | `integral_inner_laplacian_right_eq_left` | 5 | wait; pin's whole-space IBP suffices |
| #41477 | Hilbert–Schmidt inner product and norm | open (awaiting-author), 2026-08-03, `77a22d08a3ff5b36c991c474f5309f86622ff0bb` | `hilbertSchmidt_norm_sq_eq_sum_norm_sq`, … | HS | skip (design disputed on Zulip); our `gradNormSq` + DG bridge |
| #43905 | Morrey's inequality | open, `b5e9165051947f9b4ca8870fc983127ea2d69421` | — | Sobolev | skip (out of scope) |
| #44525, #44994 | Schatten operators; trace on Hilbert spaces | draft / open | — | HS | skip |
| #44618 | powers of linear forms span homogeneous polynomials | open, `97a6fb8d1489fe72d1bd12a047278d5f3353eea0` | `homogeneousSubmodule_eq_span_pow` | 4 | skip |
| #43179 | radial Schwartz functions | open, `14e26e7afc5dc154b868bf7a18905f97843c969a` | `RadialSchwartzMap` | 1 | skip |
| #26221, #36036, #43020, #43052, #43106, #45069, #43657, #33714, #45315 | covariant derivatives, curvature, connection Laplacian, round-sphere metric, forms (grunweg, mpacholski, korbonits, kbuzzard, …) | open/draft | intrinsic Riemannian geometry | 5, 6 | skip (intrinsic; L) |
| #39389, #39384, #40206, #22861, #17500, #20656 | spherical coords (ℝ³), box Stokes for forms, Koszul, bilinear trace, shifted Legendre, sphere tangent maps | closed unmerged / superseded | — | — | n/a |

Zulip threads (2026 threads: `https://leanprover.zulipchat.com/#narrow/near/<id>`):
- *Is there code for X?* "integral over sphere" (2024-02): use `Measure.toSphere`. "Spherical coordinates" (2025): only `polarCoord`, `homeomorphUnitSphereProd`. "Finding n-dimensional polar coordinate formula for sobolev." (2026-04-30, id 592442612): not in Mathlib.
- *PR reviews* "#43904 #43905 polar coordinates for lintegral, Morrey's ineq" (2026-09, id 626893967); "#34697 the Euclidean volume measure" (merged `euclideanHausdorffMeasure`).
- *Is there code for X?* "Laplacian" (2024–2025): design of `InnerProductSpace.laplacian`; no Riemannian Laplacian in Mathlib.
- *Physlib* "Hydrogen atom" (2026-04, id 590583100): wish to define spherical harmonics; no code.
- *maths* "Stokes' theorem", *mathlib4* "Current Status of the Stokes' theorem" (2025): no Stokes on manifolds in Mathlib.
- *maths* "Is this a manifold?" (2026-07/08, id 615624755): Riemannian structure on the sphere → PR #43657.
- *mathlib4* "!4#41477 Hilbert-Schmidt inner product and norm" (2026, id 629309688): unresolved design.
- *new members* "Introduction: Merrick Hua" (2025-09, id 539470240): Kebekus mentions having formalized "a few things about harmonic maps" — location not found.
- *Tau Ceti* "new results" / "Getting started: roadmaps" (2026-07 to 12): source of §2.7.

Negative PR/Zulip queries (nothing relevant): "spherical harmonic(s)", "Gegenbauer", "zonal", "Funk", "Hardy inequality", "Hardy in:title", "harmonic map", "Jacobi field", "second variation", "energy functional", "divergence theorem", "Gauss-Green", "Laplace-Beltrami", "Bochner formula", "orthogonalGroup", "toEuclideanLin", "Frobenius norm fderiv", "Parseval", "Rayleigh", "homogeneous function".

## 4. Ingredients with NO existing code (we build them)

1. **Polar decomposition of the Euclidean Laplacian** for degree-0 / degree-j homogeneous functions, and `Δ(|x|^{2a} P_j) = 2a(2j+2a+d−1)|x|^{2a−2} P_j` (main.tex l.331).
2. **Spectral half of spherical harmonics on `S^d`** (TauCeti supplies the polynomial/completeness half):
   - the eigenvalue identity `Δ_{S^d} Y = −j(j+d−1) Y` for restricted harmonic polynomials, orthogonality of different degrees, the projections `Π_j`, Parseval for `u` **and for `∇u`** (`eq:defect`);
   - the minimal input for d = 3 is the gap `∫|∇g|² ≥ 2(d+1)∫g²` for `g ⊥ {1, ξᵢ}`;
   - arxiv-2312 has a private version that is only usable as a reference.
3. **Integration by parts on `S^d`** in the extrinsic encoding (DG and TauCeti have intrinsic manifold versions only).
4. **Harmonic maps into spheres**: link equation, Jacobi / shifted form, `lem:pairs` identities (`eq:single`, `eq:all`, `eq:conformal`, `eq:stress`), stress–energy tensor `|∇u|² g/2 − FᵀF`.
5. **Gegenbauer polynomials / Funk–Hecke** (not needed on our route; spherical-kissing has the recurrence only).
6. **Sphere moments** `∫ ξᵢ ξⱼ = δᵢⱼ/(d+1)` (after copying the invariance lemma, S).
7. **Bridge `Aᵀ A = 1 ↔ toEuclideanLin A` is an isometry** (S). Mathlib has the other direction (`LinearIsometryEquiv.toMatrix_mem_unitaryGroup`).

(The 1-D sharp Hardy inequality, listed as missing in an earlier draft, exists in TauCeti, §2.7.)

## 5. Recommended port queue (for the n = 4 headline)

1. DG `Polar/Evaluation.lean` → `HarmonicMap/Port/Polar.lean` (same pin, near-verbatim).
2. TauCeti `Hardy/Radial/Basic.lean` + `Hardy/Radial/Sharp.lean` (+ `MeasureTheory/Integral/Dilation.lean`) → `link_of_homogeneous` sharpness step. Newer Mathlib: expect small fixes.
3. Mathlib PR #43604 `laplacian_comp_smul` (scaling of `Δ` under dilations).
4. DG `HilbertSchmidt.lean` (or only `hilbertSchmidtInner` + `_eq_sum`) → bridge lemma `gradNormSq_eq_hilbertSchmidtInner`.
5. lean-spherical `map_unitSurfaceMeasure_linearIsometry`.
6. DG `Laplacian.lean` + `DirectionalJets.lean` + `Radial.lean`.
7. For `link_classification_d3`: TauCeti `MvPolynomial/Harmonic.lean`, `Analysis/MvPolynomial/{Laplacian,Sphere}.lean` (Fischer decomposition, L² completeness); pharmonicpoly `MvPolyLaplacian`, `GradientEuler` as needed.

Each copied file gets a header comment with source URL, commit, license and original authors. It must pass our gates: no `sorry`, no `native_decide`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`.

**Do not copy:** BrookWW SmallEnergy / Stratification (no license), mingfengchen99 (no license), winstonyin (no license), richardsondx (inconsistent license — ask first).

## 6. Survey for the strain inequality, main.tex II.A.2 (2026-12-22)

Method: grep of Mathlib at the pin and of this repository; Loogle; the GitHub API for the repositories of §2. LeanSearch did not answer.

| Need | Result | Action |
|---|---|---|
| Bochner or Weitzenböck formula for maps, harmonic maps, second variation, `\|∇\|∇u\|\|² ≤ (1 − 1/d)\|∇du\|²` | not in Mathlib; DG has only the intrinsic, chart-based Bochner formula (unchanged since §2.1) | built, extrinsic: `Link/Hessian.lean`, `Link/TensorField.lean` |
| Trace-free symmetric matrices, `L Lᵗ` estimate | nothing | built: `LinearAlgebra/TraceFree.lean` |
| Independence of the orthonormal basis for `∑ ‖T eᵢ‖²`, `∑ ⟨S eᵢ, T eᵢ⟩` | no Mathlib lemma; one private lemma in `Link/FiveGram.lean` | built from `OrthonormalBasis.sum_inner_mul_inner`: `LinearAlgebra/OrthonormalTrace.lean` |
| Orthonormal basis with a given first vector and diagonal Gram matrix | pieces in Mathlib: `LinearMap.IsSymmetric.eigenvectorBasis`, `Orthonormal.exists_orthonormalBasis_extension_of_card_eq` | to assemble (`exists_orthonormalBasis_diagonal`) |
| Symmetry of the second derivative, product rules, `√` and inverse, Bessel, bounded integrable functions | Mathlib: `ContDiffAt.isSymmSndFDerivAt`, `HasFDerivAt.inner`, `ContDiffOn.sqrt`, `Orthonormal.sum_inner_products_le`, `Integrable.of_bound` | use |
| Certificates for one-variable polynomials | no tactic beyond `nlinarith`; `polyrith` needs the network | `nlinarith` with hints |

Nothing was copied or ported.

## 7. Survey for the array formulas, main.tex II.A.1 (2026-12-23)

Method: grep of Mathlib at the pin and of this repository; Loogle; the GitHub API; the files of TauCeti (commit `0cbc0c7`) read directly. General web search
engines gave no results from here.

| Need | Result | Action |
|---|---|---|
| Rotations `ξ_i ∂_b − ξ_b ∂_i` acting on functions or polynomials, the operator `𝒯` of (E.A4), vector spherical harmonics | no Lean code found. Mathlib has `so(n)` only as skew matrices; TauCeti has the action of the group O(n) on harmonic polynomials (§2.7), not of its Lie algebra | built: `Defs/CurrentOperator.lean`, `Sphere/CurrentOperator.lean` |
| Second variation or Jacobi operator of harmonic maps | no Lean code found | the project's own `Link/JacobiBilin.lean`, `Link/Conformal.lean` |
| Traces over an orthonormal basis | Mathlib `OrthonormalBasis.sum_inner_mul_inner`, `sum_sq_inner_right`; project `LinearAlgebra/OrthonormalTrace.lean` | use; one lemma added (`sum_inner_rotation_deriv`) |
| Multiplication by coordinates on harmonics, Parseval for projections | project `Sphere/Ladder.lean`, `Sphere/SphereMul.lean`, `Analysis/L2Parseval.lean` | use |
| Polynomials: Euler's formula, harmonic part of `ξ_b P` | Mathlib `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv`; project `exists_inner_mul_harmonicPoly` | use |

Nothing was copied or ported. Possible cleanup, not done: `Sphere/HarmonicPoly.lean` and `Sphere/Parseval.lean` contain the same ten private lemmas on the Laplacian of
polynomials, and `integral_deriv_sq_comp_div` is private in two files.

## 8. Projection bounds, main.tex II.A.3 (2026-12-23)

Mathlib has no von Neumann or Ky Fan trace inequality for symmetric matrices at the pin (checked by grep). It is not needed: see the decisions
in Headline 6 of `BLUEPRINT.md`. Used from Mathlib: `Orthonormal.sum_inner_products_le`, `Finset.sum_mul_sq_le_sq_mul_sq`, `discrim_le_zero`,
`Complex.norm_mul_cos_arg`. Nothing was copied or ported.

## 9. Initial bounds, main.tex II.1 (2026-12-23)

Nothing was copied or ported. Mathlib has Birkhoff's theorem for doubly stochastic matrices, but no theorem that majorized vectors are convex combinations of
permutations; it is not needed, because explicit weights replace that step (Headline 7 of `BLUEPRINT.md`). Used from Mathlib:
`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`, `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `discrim_le_zero`, `Real.le_sqrt_of_sq_le`,
`LinearMap.IsSymmetric.eigenvalues_antitone`.

## 10. The remaining chapters of Part II, main.tex II.2–II.7 and II.B–II.D (2026-12-24)

Nothing new was copied or ported; the attributed code from earlier surveys (`Sphere/Moments.lean`, `Sphere/HarmonicPoly.lean`) is used again; the attributed lines of `Sphere/Moments.lean` on isometries are now in `Sphere/Isometry.lean`, which the former imports. Checked by grep at the pin:

- **Spherical harmonics, ladder identities, tridiagonal forms:** Mathlib has none. The ladder on `L²(S^d)` was already in the repository (`Sphere/Ladder.lean`, `Analysis/HarmonicLadder.lean`); `Analysis/BandOperator.lean`,
  `Analysis/QuadraticLadder.lean` and `Sphere/TensorStep.lean` are new.
- **Polynomial moments of the sphere:** Mathlib has only the polar decomposition (`MeasureTheory/Constructions/HaarToSphere.lean`). The moments of degree at most four, and those of `|L ξ|²` up to the degree needed in II.C.2, are proved here.
- **Exterior products:** Mathlib has the algebraic `exteriorPower`, without an inner product that fits the paper's normalization. The components `(a_i b_j - a_j b_i) / √2` are used, as in the frozen definitions.
- **Reverse Hölder inequality for the length (II.C.1):** no counterpart in Mathlib. The Beta integrals needed are elementary; they are evaluated with `integral_Ioi_of_hasDerivAt_of_nonneg`, without `betaIntegral` or gamma functions.
- **Used from Mathlib:** `lintegral_liminf_le` (Fatou), `integral_Ioi_of_hasDerivAt_of_nonneg`, `ContinuousLinearMap.integral_comp_comm`, `OrthonormalBasis.sum_inner_mul_inner`, `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv`,
  `Submodule.eq_starProjection_of_mem_orthogonal`, `norm_integral_le_of_norm_le`, `Finset.sum_mul_sq_le_sq_mul_sq`, `Summable.tsum_le_tsum`.
