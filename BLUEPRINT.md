# BLUEPRINT — smooth `th:main`, n = 4

**Goal (verbatim):** Prove `main_n4` in HarmonicMap/Statement.lean (frozen) via
`link_of_homogeneous` (main.tex lines ~258–271) and `link_classification_d3`
(eq:defect, lem:pairs eq:all, pr:low case d = 3). Before creating any
infrastructure node, check REUSE.md and search again; leaves that can be
discharged by existing or ported code must cite the source. Build the
remaining spherical-harmonic and polar-coordinate infrastructure as
general-d lemmas for reuse in d = 4, 5, 6.

**Headline:** `decl: HarmonicMap/Statement.lean:HarmonicMap.main_n4`
(frozen intermediate statements: `HarmonicMap/Statement.lean:HarmonicMap.link_of_homogeneous`,
`HarmonicMap/Statement.lean:HarmonicMap.link_classification_d3`).

**Started:** 2026-12-13. Pin: Lean v4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Pinned conventions

Fixed by `CLAUDE.md` and the frozen definitions in `HarmonicMap/Defs/`:

- `ℝ^m = EuclideanSpace ℝ (Fin m)`; `S^k = Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1`;
  link dimension `d = n − 1`; links are `u : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (k+1))`,
  read only on the unit sphere.
- Laplacian: Mathlib `Laplacian.laplacian` (`Δ = ∑ᵢ ∂ᵢ² = div ∇`, non-positive), instance
  `InnerProductSpace.instLaplacian`. Harmonic-map equation `ΔU + |∇U|² U = 0` = `IsHarmonicMapOn`.
- `|∇f|²(x)` = `gradNormSq f x = ∑ i, ‖fderiv ℝ f x (stdOrthonormalBasis ℝ E i)‖ ^ 2`.
- Extrinsic calculus on `S^d`: a function `u` on `S^d` is `homExt u x = u (‖x‖⁻¹ • x)`;
  smoothness = `ContDiffOn ℝ ∞ (homExt u) {0}ᶜ`; `du`, `|∇u|²`, `Δu` are those of `homExt u` on the sphere.
- Smoothness is `C^∞` = `ContDiff(On) ℝ ∞` (`∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`, NOT `ω`).
- Integrals over `S^d` use the normalized measure `sphereMeasure E = (volume.toSphere univ)⁻¹ • volume.toSphere`.
  Raw polar coordinates use Mathlib `volume.toSphere` and `Measure.volumeIoiPow`.
- `h = hShift d = (d − 1)² / 4`; `H(W) = shiftedJacobiForm (hShift d) u W`; Jacobi form `Q(W) = shiftedJacobiForm 0 u W`.
- Conclusions: `∃ A : Matrix (Fin (k+1)) (Fin (d+1)) ℝ, Aᵀ * A = 1 ∧ …` with `Matrix.toEuclideanLin A`.
- Hypothesis discipline: public lemmas carry only genuine mathematical hypotheses; no hypothesis
  packaging; no new `class`/`axiom`; no `native_decide`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`.
- Frozen: `HarmonicMap/Statement.lean` statements and the `HarmonicMap/Defs/*` definitions they use.
  New definitions go in new files under `HarmonicMap/Defs/`.
- Generality: spherical-harmonic, sphere-calculus and polar-coordinate lemmas are stated for general `d`
  (and general target dimension `k` where natural), for reuse in `d = 4, 5, 6`.
- Reuse: every infrastructure node is checked against `REUSE.md` + a fresh search; a leaf to be
  discharged by ported code carries `citation: <repo>@<commit>:<file>:<decl> (port)`.
- Files use the module system (`module`, `public import`, `@[expose] public section`).

- Integrals of `F`-valued maps require a complete target (Mathlib's Bochner integral is `0` otherwise):
  lemmas integrating `F`-valued maps carry `[FiniteDimensional ℝ F]` (orchestrator fix, 2026-12-14).

## New definitions (not nodes; in `HarmonicMap/Defs/`)

- `sepTestField η W x = η ‖x‖ • homExt W x` (`Defs/RadialTest.lean`) — test field Ψ(rξ) = η(r)W(ξ), l.260–261.
- `gradInner f g x = ∑ᵢ ⟪Df eᵢ, Dg eᵢ⟫` (`Defs/GradInner.lean`) — polarization of `gradNormSq`.
- `sphereAverage u = ∫ u dσ` (`Defs/RoundHarmonics.lean`) — ū, l.343.
- `firstHarmonic u = (dim E) ∫ ⟪ξ,·⟫ u ξ dσ : E →L[ℝ] F` (`Defs/RoundHarmonics.lean`) — v = Π₁u = Aξ, l.344.

## Tree

Format per node: decl · status · citation · parents · children · sketch (non-leaf) · audit
(cv = citation-verified, ds = dependency-sufficient, ac = adversarial-clean incl. degeneracy, gc = glue-compiled).

### main-n4
- decl: HarmonicMap/Statement.lean:HarmonicMap.main_n4
- prose: A nonconstant smooth stable harmonic map U : ℝ⁴\{0} → S³, homogeneous of degree zero, is x ↦ A(x/|x|)
  with AᵀA = 1 (smooth th:main (1), n = 4).
- status: pending · citation: n/a · parents: [] · children: [link-of-homogeneous, link-classification-d3]
- sketch: link_of_homogeneous 3 3 U hU gives IsStableLink 3 3 U; rescale x ↦ ‖x‖⁻¹x (homogeneity) to move
  nonconstancy and the conclusion between ℝ⁴\{0} and S³; apply link_classification_d3. (Scratch-verified 2026-12-13.)
- audit: cv n/a · ds NO · ac NO · gc NO

### link-of-homogeneous
- decl: HarmonicMap/Statement.lean:HarmonicMap.link_of_homogeneous
- prose: smooth half of pr:link (l.258–271): U smooth, degree-0 homogeneous, harmonic, stable on ℝ^{d+1}\{0}
  ⇒ IsStableLink d k U. All d (user decision 2026-12-13).
- status: pending · parents: [main-n4]
- children: [homext-eqon-of-homogeneous, isharmonicmapon-congr-open, radial-hardy-sharp, septestfield-admissible,
  second-variation-separation, shifted-jacobi-hshift]
- sketch: contDiffOn via ContDiffOn.congr + homext-eqon-of-homogeneous; mapsTo via sphere ⊆ {0}ᶜ; harmonic via
  isharmonicmapon-congr-open (f = homExt U, g = U, s = {0}ᶜ). Stable: fix W, N = ∫‖W‖² ≥ 0, Q = shiftedJacobiForm 0 U W;
  shifted-jacobi-hshift turns the goal into 0 ≤ Q + hN. For c > h, radial-hardy-sharp gives η with b > 0 and a < cb;
  septestfield-admissible + hU.stable + second-variation-separation give 0 ≤ M(aN + bQ), M > 0, so Q ≥ −cN; c ↓ h.
  (Stage B: 3/3 candidates; reconciler elaborated the full glue in scratch.)
- audit: cv n/a · ds NO · ac NO · gc NO

### link-classification-d3
- decl: HarmonicMap/Statement.lean:HarmonicMap.link_classification_d3
- prose: pr:low, d = k = 3 (l.404–410): a nonconstant smooth link S³ → S³ satisfying eq:link is ξ ↦ Aξ, AᵀA = 1.
- status: pending · parents: [main-n4]
- children: [defect-pos, energy-le-three-c-d3, sphere-integral-normsq-one, eq-affine-of-energy-le, orthogonal-of-affine]
- sketch: c := 1 − ‖ū‖² > 0 (defect-pos); E ≤ 3c (energy-le-three-c-d3); ∫‖u‖² = 1 (sphere-integral-normsq-one), so
  E ≤ 3(∫‖u‖² − ‖ū‖²); eq-affine-of-energy-le (d = 3) gives u = ū + firstHarmonic u on S³; orthogonal-of-affine
  (with hu.harmonic and c > 0) gives A. (Stage B: 3/3 candidates; eq:defect assembly promoted to the general-d nodes
  energy-defect-ge / eq-affine-of-energy-le by the orchestrator.)
- audit: cv n/a · ds NO · ac NO · gc NO

## Layer 2+ — link-of-homogeneous subtree

### homext-eqon-of-homogeneous
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.homExt_eqOn_of_homogeneous
- prose: a positively degree-0 homogeneous U equals homExt U on {0}ᶜ.
- status: leaf · parents: [link-of-homogeneous] · audit: ac NO

### isharmonicmapon-congr-open
- decl: HarmonicMap/Calculus/Harmonic.lean:HarmonicMap.isHarmonicMapOn_congr_of_eqOn_isOpen
- prose: IsHarmonicMapOn transfers between maps agreeing on an open superset (Mathlib laplacian_congr_nhds,
  Filter.EventuallyEq.fderiv_eq).
- status: leaf · parents: [link-of-homogeneous] · audit: ac NO

### radial-hardy-sharp
- decl: HarmonicMap/Analysis/RadialHardy.lean:HarmonicMap.exists_radialHardy_sharp
- prose: for every d and c > hShift d: ∃ smooth compactly supported η, vanishing near 0, with 0 < ∫ r^d r⁻² η² and
  ∫ r^d η'² < c ∫ r^d r⁻² η² (l.267–271).
- status: pending (Stage C: d ≥ 2 via TauCeti port, d < 2 own) · parents: [link-of-homogeneous]
- citation (port, d ≥ 2): TauCetiProject/TauCeti@0cbc0c7478bfe63a61e0380dde483d6e9017c1c2 :
  TauCeti/Analysis/Calculus/Hardy/Radial/Sharp.lean:126 exists_smooth_radialHardy_weighted_lt (m = d − 2)
- audit: cv NO · ds NO · ac NO · gc NO

### septestfield-admissible
- decl: HarmonicMap/Link/RadialTest.lean:HarmonicMap.sepTestField_isAdmissibleVariation
- prose: sepTestField η W is an admissible variation of a degree-0 homogeneous U for a link variation W and η smooth,
  compactly supported, vanishing near 0.
- status: leaf · parents: [link-of-homogeneous] · audit: ac NO

### second-variation-separation
- decl: HarmonicMap/Link/Separation.lean:HarmonicMap.secondVariation_sepTestField_eq
- prose: Q_U(sepTestField η W) = M((∫ r^d η'²)∫‖W‖² dσ + (∫ r^d r⁻² η²) Q(W)), M = volume.toSphere.real univ (l.263–266).
- status: pending (Stage C) · parents: [link-of-homogeneous]
- children (tentative): [gradnormsq-septestfield, gradnormsq-homext-smul, homext-eqon-of-homogeneous, integral-polar,
  integral-ioipow]
- audit: ds NO · ac NO · gc NO

### shifted-jacobi-hshift
- decl: HarmonicMap/Link/JacobiForm.lean:HarmonicMap.shiftedJacobiForm_hShift_eq
- prose: H = Q + h‖W‖²_{L²} for smooth u, W (l.287), including integrability on the compact sphere.
- status: leaf · parents: [link-of-homogeneous] · audit: ac NO

### gradnormsq-septestfield
- decl: HarmonicMap/Link/Separation.lean:HarmonicMap.gradNormSq_sepTestField_apply
- prose: |∇(η(‖x‖) homExt W)|²(x) = η'(‖x‖)²‖homExt W x‖² + η(‖x‖)²|∇ homExt W|²(x) for x ≠ 0 (cross term vanishes).
- status: pending (Stage C) · parents: [second-variation-separation] · children (tentative): [fderiv-homext-radial-zero]

### fderiv-homext-radial-zero
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.fderiv_homExt_apply_self_eq_zero
- prose: D(homExt W)(x) x = 0 for x ≠ 0 (Euler in degree 0; Mathlib HasFDerivAt.apply_self_eq_smul_of_eventuallyEq).
- status: leaf · parents: [gradnormsq-septestfield] · audit: ac NO

### gradnormsq-homext-smul
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.gradNormSq_homExt_smul
- prose: |∇ homExt W|²(r x) = r⁻²|∇ homExt W|²(x) for r > 0, x ≠ 0 (Mathlib fderiv_comp_smul).
- status: leaf · parents: [second-variation-separation] · audit: ac NO

### integral-polar
- decl: n/a (ported infra) · citation: HarmonicMap/Port/Polar.lean:HarmonicMap.integral_polar, ported verbatim from
  qinz1yang/differential-geometry@260d78bde1734eea2c25ed8b015c254d680f481f :
  DifferentialGeometry/Analysis/Integration/Measure/Polar/Evaluation.lean:179 (Apache-2.0, same pin; compiles, no sorry)
- status: infra · parents: [second-variation-separation] · audit: cv NO

### integral-ioipow
- decl: n/a (ported infra) · citation: HarmonicMap/Port/Polar.lean:HarmonicMap.integral_ioiPow (same source, l.88)
- prose: ∫ F ∂volumeIoiPow d = ∫_{r>0} r^d • F r.
- status: infra · parents: [second-variation-separation] · audit: cv NO

## Layer 2+ — link-classification-d3 subtree

### defect-pos
- decl: HarmonicMap/Link/Defect.lean:HarmonicMap.defect_pos
- prose: a nonconstant smooth link has 1 − ‖ū‖² > 0 (l.346). General d, k.
- status: leaf · parents: [link-classification-d3] · audit: ac NO

### energy-le-three-c-d3
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.energy_le_three_c_d3
- prose: for IsStableLink 3 3 u: E ≤ 3(1 − ‖ū‖²) (eq:all with h = 1, l.373, 409).
- status: pending (Stage C: decompose through a general-(d,k) eq:all identity) · parents: [link-classification-d3]
- audit: ds NO · ac NO · gc NO

### sphere-integral-normsq-one
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.sphere_integral_normSq_one
- prose: ∫‖u‖² dσ = 1 for a smooth link (normalized measure).
- status: leaf · parents: [link-classification-d3] · audit: ac NO

### eq-affine-of-energy-le
- decl: HarmonicMap/Sphere/Defect.lean:HarmonicMap.eq_affine_of_energy_le
- prose: equality case of eq:defect, general d, finite-dim target: E ≤ d(∫‖u‖² − ‖ū‖²) ⇒ u = ū + v on S^d (l.351).
- status: pending (non-leaf) · parents: [link-classification-d3]
- children: [energy-defect-ge, vanish-of-integral-normsq-zero] (+ smoothness of homExt of a linear map: Stage C)
- sketch: energy-defect-ge gives (d+2)∫‖w‖² ≤ E − d·var ≤ 0 for w = u − ū − v; so ∫‖w‖² = 0; vanish-of-integral-normsq-zero.
- audit: ds NO · ac NO · gc NO

### energy-defect-ge
- decl: HarmonicMap/Sphere/Defect.lean:HarmonicMap.energy_defect_ge
- prose: eq:defect (l.347–350), general d: (d+2)∫‖u − ū − v‖² ≤ E − d(∫‖u‖² − ‖ū‖²).
- status: pending (Stage C) · parents: [eq-affine-of-energy-le]
- children (tentative): [firstharmonic-projection, sphere-inner-mean-zero, isprobability-spheremeasure, gradnormsq-add,
  sphere-green-identity, laplacian-homext-linear, spectral-gap] (+ Pythagoras)
- audit: ds NO · ac NO · gc NO

### orthogonal-of-affine
- decl: HarmonicMap/Link/Rigidity.lean:HarmonicMap.orthogonal_of_affine
- prose: equality argument (l.351–354), general d, k: affine harmonic link with c > 0 ⇒ ū = 0, AᵀA = 1.
- status: pending (Stage C) · parents: [link-classification-d3]
- children (tentative): [sphere-integral-laplacian-zero, laplacian-homext-linear]
- audit: ds NO · ac NO · gc NO

### vanish-of-integral-normsq-zero
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.vanish_of_integral_normSq_zero
- status: leaf · parents: [eq-affine-of-energy-le] · audit: ac NO

### isprobability-spheremeasure
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.isProbabilityMeasure_sphereMeasure
- status: leaf · parents: [energy-defect-ge] · audit: ac NO

### sphere-inner-mean-zero
- decl: HarmonicMap/Sphere/Moments.lean:HarmonicMap.sphere_inner_mean_zero
- prose: ∫⟪ξ,a⟫ dσ = 0. Port aid: roos-j/lean-spherical@f0dde64dcef87118c1d1dc9253e039da8f3f0482 :
  LeanSpherical/Auto/RadialFourierTransform.lean:154 map_unitSurfaceMeasure_linearIsometry (O(d)-invariance).
- status: leaf · parents: [energy-defect-ge, firstharmonic-projection] · audit: ac NO

### sphere-inner-moment
- decl: HarmonicMap/Sphere/Moments.lean:HarmonicMap.sphere_inner_moment
- prose: ∫⟪ξ,a⟫⟪ξ,b⟫ dσ = ⟪a,b⟫/(d+1). Same port aid as sphere-inner-mean-zero.
- status: leaf · parents: [firstharmonic-projection] · audit: ac NO

### sphere-green-identity
- decl: HarmonicMap/Sphere/Green.lean:HarmonicMap.sphere_green_identity
- prose: ∫ gradInner (homExt f)(homExt g) dσ = −∫ ⟪Δ(homExt f), g⟫ dσ on S^d (extrinsic Green, general d).
- status: pending (Stage C; build via integral-polar + Mathlib whole-space IBP) · parents: [energy-defect-ge,
  sphere-integral-laplacian-zero]
- audit: ds NO · ac NO · gc NO

### sphere-integral-laplacian-zero
- decl: HarmonicMap/Sphere/Green.lean:HarmonicMap.sphere_integral_laplacian_zero
- prose: ∫ Δ(homExt g) dσ = 0.
- status: pending (non-leaf) · parents: [orthogonal-of-affine] · children: [sphere-green-identity]
- sketch: for e ∈ F apply sphere-green-identity with (f, g) := (g, fun _ => e): the gradient of a constant is 0, so
  ∫⟪Δ(homExt g), e⟫ = 0 for every e; move the inner product out of the integral (`integral_inner`); conclude
  ∫ Δ(homExt g) = 0 (for incomplete F the Bochner integral is 0 by definition).
- audit: ds NO · ac NO · gc NO

### laplacian-homext-linear
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.laplacian_homExt_linear
- prose: Δ(homExt L) ξ = −(dim E − 1) L ξ on the unit sphere (λ₁ = d, l.303).
- status: leaf · parents: [energy-defect-ge, orthogonal-of-affine] · audit: ac NO

### firstharmonic-projection
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.firstHarmonic_projection
- prose: ∫ v dσ = 0 and ∫⟪ξ,a⟫ v = ∫⟪ξ,a⟫ u for v = firstHarmonic u.
- status: pending (Stage C) · parents: [energy-defect-ge] · children (tentative): [sphere-inner-moment, sphere-inner-mean-zero]

### spectral-gap
- decl: HarmonicMap/Sphere/SpectralGap.lean:HarmonicMap.spectral_gap
- prose: λ₂ = 2(d+1) gap: g ⊥ {1, ξᵢ} ⇒ 2(d+1)∫‖g‖² ≤ ∫|∇g|² (l.324–339). General d, finite-dim target.
- status: pending (Stage C; the spherical-harmonic engine) · parents: [energy-defect-ge]
- port aids: TauCetiProject/TauCeti@0cbc0c7478bfe63a61e0380dde483d6e9017c1c2 : Analysis/MvPolynomial/Sphere.lean
  (harmonicSphereRestriction, L² completeness), RingTheory/MvPolynomial/Harmonic.lean (fischerEquiv),
  Analysis/MvPolynomial/Laplacian.lean (laplacian_eval_euclidean); na0b/pharmonicpoly-lean (MvPolyLaplacian, GradientEuler).
- audit: ds NO · ac NO · gc NO

### gradnormsq-add
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradNormSq_add
- status: leaf · parents: [energy-defect-ge] · audit: ac NO
