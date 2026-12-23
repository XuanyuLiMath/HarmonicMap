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

**Phase 2 complete:** 2026-12-16. All 73 leaves proven; no `sorry` in `HarmonicMap/`; `#print axioms` of `main_n4` and of every
node shows only `propext`, `Classical.choice`, `Quot.sound` (`.blueprint/axiomsAll.lean`). Two leaf statements gained
`[BorelSpace E]` (shifted-jacobi-hshift, firstharmonic-apply); no other statement changed (`.blueprint/sigSweep.sh`).

**Phase 1 complete:** 2026-12-14. 112 nodes (2 infra, 73 leaf, 37 non-leaf with glue compiled); the 73 `sorry`s on
disk are exactly the leaves. Final whole-tree completeness audit `wf_e6ab5645-3c0`: 37/37 non-leaves, 0 BLOCKING.
Next: `/fill`.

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
- `linkTestField u b ξ = (b − ⟪u ξ,b⟫u ξ) − (⟪ū,u ξ⟫b − ⟪b,u ξ⟫ū)` (`Defs/LinkTestField.lean`) — W_b = Pb − K_b u, lem:pairs l.365.
- `sphericalEigenvalue d j = j(j+d−1)`, `sphericalHarmonic d j` (L²-span of restricted harmonic homogeneous degree-j
  polynomials), `harmonicComponentSq d j g = ‖Π_j g‖²` (`Defs/Harmonics.lean`) — l.324–339.
- `sphereRestrict d : MvPolynomial (Fin (d+1)) ℝ →ₐ[ℝ] C(S^d, ℝ)` (`Defs/Harmonics.lean`) — polynomial restriction (density).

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
- audit: cv n/a · ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### link-of-homogeneous
- decl: HarmonicMap/Statement.lean:HarmonicMap.link_of_homogeneous
- prose: smooth half of pr:link (l.258–271): U smooth, degree-0 homogeneous, harmonic, stable on ℝ^{d+1}\{0}
  ⇒ IsStableLink d k U. All d (user decision 2026-12-13).
- status: pending · parents: [main-n4, main-n5, main-n6]
- children: [homext-eqon-of-homogeneous, isharmonicmapon-congr-open, radial-hardy-sharp, septestfield-admissible,
  second-variation-separation, shifted-jacobi-hshift]
- sketch: contDiffOn via ContDiffOn.congr + homext-eqon-of-homogeneous; mapsTo via sphere ⊆ {0}ᶜ; harmonic via
  isharmonicmapon-congr-open (f = homExt U, g = U, s = {0}ᶜ). Stable: fix W, N = ∫‖W‖² ≥ 0, Q = shiftedJacobiForm 0 U W;
  shifted-jacobi-hshift turns the goal into 0 ≤ Q + hN. For c > h, radial-hardy-sharp gives η with b > 0 and a < cb;
  septestfield-admissible + hU.stable + second-variation-separation give 0 ≤ M(aN + bQ), M > 0, so Q ≥ −cN; c ↓ h.
  Mathlib glue: M = volume.toSphere.real univ > 0 via Measure.toSphere_real_apply_univ (= dim E · vol(ball 0 1), dim E
  = d+1 > 0, measure_ball_pos); the limit c ↓ h via ge_of_tendsto (or an explicit δ contradiction).
  (Stage B: 3/3 candidates; reconciler elaborated the full glue in scratch; D.2 audit elaborated all but those two
  standard steps, each compiled separately.)
- audit: cv n/a · ds YES (2026-12-14 glue) · ac YES (2026-12-14 r2) · gc YES (2026-12-14 glue)

### link-classification-d3
- decl: HarmonicMap/Statement.lean:HarmonicMap.link_classification_d3
- prose: pr:low, d = k = 3 (l.404–410): a nonconstant smooth link S³ → S³ satisfying eq:link is ξ ↦ Aξ, AᵀA = 1.
- status: pending · parents: [main-n4]
- children: [defect-pos, energy-le-three-c-d3, sphere-integral-normsq-one, eq-affine-of-energy-le, orthogonal-of-affine]
- sketch: c := 1 − ‖ū‖² > 0 (defect-pos); E ≤ 3c (energy-le-three-c-d3); ∫‖u‖² = 1 (sphere-integral-normsq-one), so
  E ≤ 3(∫‖u‖² − ‖ū‖²); eq-affine-of-energy-le (d = 3) gives u = ū + firstHarmonic u on S³; orthogonal-of-affine
  (hd := by norm_num, hu.harmonic, c > 0) gives A. (Stage B: 3/3 candidates; eq:defect assembly promoted to the general-d nodes
  energy-defect-ge / eq-affine-of-energy-le by the orchestrator.)
- audit: cv n/a · ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

## Layer 2+ — link-of-homogeneous subtree

### homext-eqon-of-homogeneous
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.homExt_eqOn_of_homogeneous
- prose: a positively degree-0 homogeneous U equals homExt U on {0}ᶜ.
- status: proven · parents: [link-of-homogeneous, second-variation-separation, integral-normsq-conformalfield] · audit: ac YES (2026-12-14 r1)

### isharmonicmapon-congr-open
- decl: HarmonicMap/Calculus/Harmonic.lean:HarmonicMap.isHarmonicMapOn_congr_of_eqOn_isOpen
- prose: IsHarmonicMapOn transfers between maps agreeing on an open superset (Mathlib laplacian_congr_nhds,
  Filter.EventuallyEq.fderiv_eq).
- status: proven · parents: [link-of-homogeneous] · audit: ac YES (2026-12-14 r1)

### radial-hardy-sharp
- decl: HarmonicMap/Analysis/RadialHardy.lean:HarmonicMap.exists_radialHardy_sharp
- prose: for every d and c > hShift d: ∃ smooth compactly supported η, vanishing near 0, with 0 < ∫ r^d r⁻² η² and
  ∫ r^d η'² < c ∫ r^d r⁻² η² (l.267–271).
- status: pending (non-leaf) · parents: [link-of-homogeneous]
- children: [radialhardy-weighted-port, radialhardy-sharp-low]
- sketch: cases d < 2 (radialhardy-sharp-low, identical conclusion) / 2 ≤ d: radialhardy-weighted-port at m = d − 2
  (((d−2)+1)/2)² = hShift d via Nat.cast_sub + ring); rewrite r^(d−2+2) = r^d and r^d(r²)⁻¹ = r^(d−2) on Ioi 0
  (setIntegral_congr_fun); positivity of the mass from 0 ≤ ∫ r^d f'² < c·mass and c > hShift d ≥ 0.
  (Stage C: glue scratch-elaborated.) Scope note: the expansion offered "add 2 ≤ d"; rejected — link_of_homogeneous
  keeps all d (user decision 2026-12-13), so the d ∈ {0,1} leaf is required.
- audit: cv n/a · ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### radialhardy-weighted-port
- decl: HarmonicMap/Port/RadialHardySharp.lean:HarmonicMap.exists_smooth_radialHardy_weighted_lt
- prose: m : ℕ, c > ((m+1)/2)² ⇒ ∃ smooth compactly supported f vanishing near 0 with ∫ r^(m+2) f'² < c ∫ r^m f².
- status: proven (PORT: statement verbatim, proof to be copied-with-adaptation in /fill)
- citation (port): TauCetiProject/TauCeti@0cbc0c7478bfe63a61e0380dde483d6e9017c1c2 :
  TauCeti/Analysis/Calculus/Hardy/Radial/Sharp.lean:126 exists_smooth_radialHardy_weighted_lt (Apache-2.0; statement
  re-verified verbatim against the local snapshot 2026-12-14). Port unit: + private radialLogProfile helpers,
  Hardy/Radial/Basic.lean radialHardy_weighted_remainder, MeasureTheory/Integral/Dilation.lean integral_deriv_sq_comp_div.
- parents: [radial-hardy-sharp] · audit: cv YES (2026-12-14 r1) · ac YES (2026-12-14 r1)

### radialhardy-sharp-low
- decl: HarmonicMap/Analysis/RadialHardy.lean:HarmonicMap.exists_radialHardy_sharp_of_lt_two
- prose: the d ∈ {0,1} cases (negative-power mass weight r^{d−2}): log substitution r = eᵗ, η = r^{−(d−1)/2} g(log r),
  g a dilated bump; quotient → ((d−1)/2)² (l.267).
- status: proven · parents: [radial-hardy-sharp] · audit: ac YES (2026-12-14 r1)

### septestfield-admissible
- decl: HarmonicMap/Link/RadialTest.lean:HarmonicMap.sepTestField_isAdmissibleVariation
- prose: sepTestField η W is an admissible variation of a degree-0 homogeneous U for a link variation W and η smooth,
  compactly supported, vanishing near 0. Requires [FiniteDimensional ℝ E] (D.3b round 1: without it HasCompactSupport
  fails — a closed bounded shell is not compact in infinite dimension; Lean-refuted at ℓ²). Added 2026-12-14.
- status: proven · parents: [link-of-homogeneous] · audit: ac YES (2026-12-14 r2)

### second-variation-separation
- decl: HarmonicMap/Link/Separation.lean:HarmonicMap.secondVariation_sepTestField_eq
- prose: Q_U(sepTestField η W) = M((∫ r^d η'²)∫‖W‖² dσ + (∫ r^d r⁻² η²) Q(W)), M = volume.toSphere.real univ (l.263–266).
- status: pending (non-leaf) · parents: [link-of-homogeneous]
- children: [gradnormsq-septestfield, gradnormsq-homext-smul, homext-eqon-of-homogeneous, gradnormsq-eqon-homext,
  homext-smul-eq, integral-radial-angular-tosphere, integral-tosphere-smul-spheremeasure,
  integrable-septestfield-radial-term, integrable-septestfield-angular-term]
- sketch: a.e. (x ≠ 0) the integrand is t1 + t2, t1 = η'(‖x‖)²‖homExt W‖², t2 = η(‖x‖)²(|∇homExt W|² − |∇homExt U|²‖homExt W‖²)
  (gradnormsq-septestfield, ‖Ψ‖² by norm_smul, gradnormsq-eqon-homext); split with the two integrability leaves;
  integral-radial-angular-tosphere on each (separability from homext-smul-eq, gradnormsq-homext-smul; homExt U smooth via
  homext-eqon-of-homogeneous); integral-tosphere-smul-spheremeasure rescales to σ; homExt W = W on S^d; ring.
  (Stage C: glue PROVED in scratch to zero sorry over the children; IsLinkVariation's ⟪U,W⟫ = 0 is unused here.)
  The expansion's duplicate child `homExt_smul` was merged into the existing homext-smul-eq.
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### gradnormsq-eqon-homext
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.gradNormSq_eqOn_homExt_of_homogeneous
- prose: degree-0 homogeneous U ⇒ |∇U|² = |∇ homExt U|² on {0}ᶜ (homext-eqon + Filter.EventuallyEq.fderiv_eq on an open set).
- status: proven · parents: [second-variation-separation] · audit: ac YES (2026-12-14 r1)

### integral-radial-angular-tosphere
- decl: HarmonicMap/Sphere/Polar.lean:HarmonicMap.integral_radialAngular_toSphere
- prose: general-E radial × angular split: integrable f with f(r•u) = ρ(r)a(u) on rays ⇒ ∫f = (∫ r^(dim−1)ρ)·∫ a d(toSphere).
- status: pending (non-leaf) · parents: [second-variation-separation]
- children: [integral-polar, integral-ioipow]
- sketch: integral-polar rewrites ∫f as an iterated sphere × volumeIoiPow integral; on each ray f(r•u) = ρ(r)a(u);
  integral-ioipow + integral_mul_const turn the inner integral into (∫ r^(dim−1)ρ)·a(u); integral_const_mul outside.
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### integral-tosphere-smul-spheremeasure
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.integral_toSphere_eq_real_smul_sphereMeasure
- prose: ∫ f d(volume.toSphere) = M ∫ f dσ, M = volume.toSphere.real univ (unfold sphereMeasure, integral_smul_measure,
  toSphere univ ∈ (0, ∞)).
- status: proven · parents: [second-variation-separation] · audit: ac YES (2026-12-14 r1)

### integrable-septestfield-radial-term
- decl: HarmonicMap/Link/Separation.lean:HarmonicMap.integrable_sepTestField_radialTerm
- status: proven · parents: [second-variation-separation] · audit: ac YES (2026-12-14 r1)

### integrable-septestfield-angular-term
- decl: HarmonicMap/Link/Separation.lean:HarmonicMap.integrable_sepTestField_angularTerm
- status: proven · parents: [second-variation-separation] · audit: ac YES (2026-12-14 r1)

### shifted-jacobi-hshift
- decl: HarmonicMap/Link/JacobiForm.lean:HarmonicMap.shiftedJacobiForm_hShift_eq
- prose: H = Q + h‖W‖²_{L²} for smooth u, W (l.287), including integrability on the compact sphere.
- status: proven · parents: [link-of-homogeneous, eq-all-sum-identity, shiftedjacobiform-linktestfield-le] · audit: ac YES (2026-12-14 r1)
- fill note (2026-12-14): signature defect found in /fill — the statement quantified over an arbitrary `[MeasureSpace E]`; without a Borel σ-algebra continuity does not give measurability, so integrals of the continuous integrands can be 0 and the identity fails (σ-algebra counterexample). Fixed by adding `[BorelSpace E]` (mirrors integral-tosphere-smul-spheremeasure); callers are at EuclideanSpace, where the instance resolves. ac re-checked by the fill verifier.

### gradnormsq-septestfield
- decl: HarmonicMap/Link/Separation.lean:HarmonicMap.gradNormSq_sepTestField_apply
- prose: |∇(η(‖x‖) homExt W)|²(x) = η'(‖x‖)²‖homExt W x‖² + η(‖x‖)²|∇ homExt W|²(x) for x ≠ 0 (cross term vanishes).
- status: pending (non-leaf) · parents: [second-variation-separation]
- children: [gradnormsq-smul-apply, gradient-comp-norm, fderiv-homext-radial-zero]
- sketch: φ := η ∘ ‖·‖, G := homExt W (sepTestField η W = φ • G by rfl). gradnormsq-smul-apply expands |∇(φG)|²;
  gradient-comp-norm gives ∇φ(x) = η'(‖x‖)‖x‖⁻¹x, so ‖∇φ‖² = η'(‖x‖)² and the cross term is a multiple of
  D(homExt W)(x) x = 0 (fderiv-homext-radial-zero). (Stage C: glue scratch-elaborated.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### gradnormsq-smul-apply
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradNormSq_smul_apply
- prose: Leibniz rule |∇(φG)|² = ‖∇φ‖²‖G‖² + 2φ⟪G, DG(∇φ)⟫ + φ²|∇G|² at a point of differentiability.
- status: proven · parents: [gradnormsq-septestfield] · audit: ac YES (2026-12-14 r1)

### gradient-comp-norm
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradient_comp_norm
- prose: ∇(η ∘ ‖·‖)(x) = η'(‖x‖)·‖x‖⁻¹x for x ≠ 0 (Mathlib fderiv_norm_sq_apply + chain rule).
- status: proven · parents: [gradnormsq-septestfield, laplacian-homext-conformalfield, fderiv-homext-conformalfield', laplacian-homext-conformalfield-eq] · audit: ac YES (2026-12-14 r1)

### fderiv-homext-radial-zero
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.fderiv_homExt_apply_self_eq_zero
- prose: D(homExt W)(x) x = 0 for x ≠ 0 (Euler in degree 0; Mathlib HasFDerivAt.apply_self_eq_smul_of_eventuallyEq).
- status: proven · parents: [gradnormsq-septestfield, exists-hessian-frame, integral-gradnormsq-inner-clm, wedgepairing-clm, exists-singular-values, gradinner-homext-laplacian, gradinner-link-comp-gradient, gram-tangential, sq-gram-hessian-le, sum-sq-tangentialhessian-eq] · audit: ac YES (2026-12-14 r1)

### gradnormsq-homext-smul
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.gradNormSq_homExt_smul
- prose: |∇ homExt W|²(r x) = r⁻²|∇ homExt W|²(x) for r > 0, x ≠ 0 (Mathlib fderiv_comp_smul).
- status: proven · parents: [second-variation-separation] · audit: ac YES (2026-12-14 r1)

### integral-polar
- decl: n/a (ported infra) · citation: HarmonicMap/Port/Polar.lean:HarmonicMap.integral_polar, ported verbatim from
  qinz1yang/differential-geometry@260d78bde1734eea2c25ed8b015c254d680f481f :
  DifferentialGeometry/Analysis/Integration/Measure/Polar/Evaluation.lean:179 (Apache-2.0, same pin; compiles, no sorry)
- status: infra · parents: [integral-radial-angular-tosphere] · audit: cv YES (2026-12-14 r1)

### integral-ioipow
- decl: n/a (ported infra) · citation: HarmonicMap/Port/Polar.lean:HarmonicMap.integral_ioiPow (same source, l.88)
- prose: ∫ F ∂volumeIoiPow d = ∫_{r>0} r^d • F r.
- status: infra · parents: [integral-radial-angular-tosphere] · audit: cv YES (2026-12-14 r1)

## Layer 2+ — link-classification-d3 subtree

### defect-pos
- decl: HarmonicMap/Link/Defect.lean:HarmonicMap.defect_pos
- prose: a nonconstant smooth link has 1 − ‖ū‖² > 0 (l.346). General d, k.
- status: proven · parents: [link-classification-d3, link-classification-d4, link-classification-d5, isometry-or-initialbounds] · audit: ac YES (2026-12-14 r1)

### energy-le-three-c-d3
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.energy_le_three_c_d3
- prose: for IsStableLink 3 3 u: E ≤ 3(1 − ‖ū‖²) (eq:all with h = 1, l.373, 409).
- status: pending (non-leaf) · parents: [link-classification-d3]
- children: [linktestfield-islinkvariation, eq-all-sum-identity, sphere-inner-average-sq-le]
- sketch: b := EuclideanSpace.basisFun (Fin 4) ℝ. eq-all-sum-identity (h := hShift 3 = 1 by norm_num) gives
  ∑_α H(W_{b_α}) = 3(1 − B) − E − 2(B − S), B = ‖ū‖², S = ∫⟪ū,u⟫². Each W_{b_α} is admissible
  (linktestfield-islinkvariation), so hu.stable + Finset.sum_nonneg give 0 ≤ ∑; sphere-inner-average-sq-le gives
  S ≤ B; linarith. (Stage C: glue scratch-elaborated against sorried children.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### sphere-integral-normsq-one
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.sphere_integral_normSq_one
- prose: ∫‖u‖² dσ = 1 for a smooth link (normalized measure).
- status: proven · parents: [link-classification-d3, energy-le-four-c-d4, link-classification-d4, link-classification-d5, fivespheredata-of-frames, moment-master-identity] · audit: ac YES (2026-12-14 r1)

### eq-affine-of-energy-le
- decl: HarmonicMap/Sphere/Defect.lean:HarmonicMap.eq_affine_of_energy_le
- prose: equality case of eq:defect, general d, finite-dim target: E ≤ d(∫‖u‖² − ‖ū‖²) ⇒ u = ū + v on S^d (l.351).
- status: pending (non-leaf) · parents: [link-classification-d3, link-classification-d4, link-classification-d5, isometry-or-initialbounds]
- children: [energy-defect-ge, vanish-of-integral-normsq-zero, contdiffon-homext-of-contdiffon]
- sketch: w := u − ū − v. energy-defect-ge + hE: (d+2)∫‖w‖² ≤ 0, so ∫‖w‖² = 0 (integral_nonneg, d+2 > 0).
  homExt w = homExt u − ū − homExt v by rfl; smooth by (hu.sub contDiffOn_const).sub
  (contdiffon-homext-of-contdiffon applied to (firstHarmonic u).contDiff.contDiffOn). vanish-of-integral-normsq-zero
  gives w = 0 on S^d; rearrange. (Stage C: glue scratch-elaborated.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### energy-defect-ge
- decl: HarmonicMap/Sphere/Defect.lean:HarmonicMap.energy_defect_ge
- prose: eq:defect (l.347–350), general d: (d+2)∫‖u − ū − v‖² ≤ E − d(∫‖u‖² − ‖ū‖²).
- status: pending (non-leaf) · parents: [eq-affine-of-energy-le, energy-le-four-c-d4, integral-sq-inner-le, energy-splitting]
- children: [sphere-pythagoras, energy-split-firstharmonic, firstharmonic-residual-moments, spectral-gap,
  contdiffon-homext-of-contdiffon]
- sketch: w := u − ū − v, W = ∫‖w‖², s = ∫‖v‖². sphere-pythagoras: ∫‖u‖² − ‖ū‖² = s + W. energy-split-firstharmonic:
  E = d·s + ∫|∇w|². homExt w smooth via contdiffon-homext-of-contdiffon (as in eq-affine-of-energy-le);
  firstharmonic-residual-moments supplies h0/h1, so spectral-gap gives 2(d+1)W ≤ ∫|∇w|². Then
  E − d(s + W) = ∫|∇w|² − dW ≥ (d+2)W (nlinarith, after an rfl bridge for the β-redex). (Stage C: glue scratch-elaborated;
  the proposed child contdiffon-homext-residual was merged into contdiffon-homext-of-contdiffon.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### orthogonal-of-affine
- decl: HarmonicMap/Link/Rigidity.lean:HarmonicMap.orthogonal_of_affine
- prose: equality argument (l.351–354), general d ≥ 1, k: affine harmonic link with c > 0 ⇒ ū = 0, AᵀA = 1.
  SIGNATURE FIX (Stage C, 2026-12-14): added `hd : 1 ≤ d` — the statement is false on S⁰ (d = 0: every map on
  {±1} is ū + v, e.g. u(1) = e₁, u(−1) = e₂ into S¹, but no matrix gives u(−1) = −u(1)). Not frozen; harmless at d = 3.
- status: pending (non-leaf) · parents: [link-classification-d3, link-classification-d4, link-classification-d5, isometry-or-initialbounds]
- children: [normsq-apply-of-affine-unit, inner-apply-of-normsq-sphere, gradnormsq-homext-affine,
  sphere-integral-laplacian-zero, exists-transpose-mul-self-of-isometry]
- sketch: b := ū, L := firstHarmonic u, c := 1 − ‖b‖². ‖b + Lξ‖ = 1 on S^d (hu.mapsTo_sphere, haff);
  normsq-apply-of-affine-unit: ‖Lξ‖² = c; inner-apply-of-normsq-sphere: ⟪Lx,Ly⟫ = c⟪x,y⟫; gradnormsq-homext-affine:
  |∇u|² = c·d on S^d. Harmonic eq: Δ(homExt u) = −(c·d)•u on S^d; integrate with sphere-integral-laplacian-zero:
  (c·d)•ū = 0, c·d ≠ 0 (hc, hd) ⇒ ū = 0 ⇒ c = 1 ⇒ L isometric; exists-transpose-mul-self-of-isometry gives M.
  (Stage C: glue scratch-elaborated with hd.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### vanish-of-integral-normsq-zero
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.vanish_of_integral_normSq_zero
- status: proven · parents: [eq-affine-of-energy-le] · audit: ac YES (2026-12-14 r1)

### contdiffon-homext-of-contdiffon
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.contDiffOn_homExt_of_contDiffOn
- prose: g C^∞ on {0}ᶜ ⇒ homExt g C^∞ on {0}ᶜ (x ↦ ‖x‖⁻¹x is C^∞ off 0 and maps into the sphere ⊆ {0}ᶜ).
- citation aid: DG@260d78bd Radial.lean fderiv_normalize_apply (REUSE §2.1); Mathlib contDiffAt_norm, ContDiffOn.comp.
- status: proven · parents: [eq-affine-of-energy-le, energy-defect-ge, energy-split-firstharmonic, conformalfield-islinkvariation, integral-gradnormsq-mul-inner-mul-inner, integral-inner-mul-fderiv-gradnormsq, integral-normsq-conformalfield, sphere-integral-fderiv-homext-apply, exists-hessian-frame, integrable-tensordensity, strainweight-spec, contdiffon-homext-conformalfield, contdiffon-homext-clm, contdiffon-homext-gradnormsq, gradinner-link-comp-gradient, gradinner-smul-conformalfield, integral-gradient-laplacian, integral-gradnormsq-mul-inner-eq-zero, integral-gram-hessian-eq, integral-sum-sq-tangentialhessian] · audit: ac YES (2026-12-14 r1)

#### eq:all subtree (energy-le-three-c-d3)

### linktestfield-islinkvariation
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.linkTestField_isLinkVariation
- prose: W_b = linkTestField u b is a link variation: homExt W_b smooth off 0, ⟪u ξ, W_b ξ⟫ = 0 on S^d (lem:pairs l.362–369).
- status: proven · parents: [energy-le-three-c-d3, eq-all-sum-identity, sum-integral-normsq-linktestfield-orthonormalbasis, energy-le-four-c-d4, shiftedjacobibilin-conformalfield-linktestfield, sq-integral-normsq-firstharmonic-le-pairing-d4, fivespheredata-of-frames, jacobi-gram-le-d5, shiftedjacobiform-linktestfield-le, integral-normsq-linktestfield-le, height-nonneg] · audit: ac YES (2026-12-14 r1)

### eq-all-sum-identity
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.shiftedJacobiForm_sum_orthonormalBasis
- prose: eq:all (l.373, proof l.380–388), general d, k and any shift h: ∑_α H_h(W_{b_α}) = k h c − (k−2)E − h(k−1)(B − S),
  c = 1 − B, B = ‖ū‖², S = ∫⟪ū,u⟫² (the paper's B(1−ν) = B − S). The h-part is h·∑∫|W_α|² = h(k c − (k−1)(B − S))
  (pointwise ∑|Pb_α|² = k, ∑⟪Pb_α,K u⟫ = k⟪ū,u⟫, ∑|K_{b_α}u|² = B + (k−1)⟪ū,u⟫²), so stating it for every h is exact;
  the orchestrator generalized hShift d → h (2026-12-14).
- status: pending (non-leaf) · parents: [energy-le-three-c-d3, energy-le-four-c-d4, fivespheredata-of-frames]
- children: [shifted-jacobi-hshift, linktestfield-islinkvariation, shiftedjacobiform-zero-sum-orthonormalbasis,
  sum-integral-normsq-linktestfield-orthonormalbasis]
- sketch: per α, shifted-jacobi-hshift (smoothness of W_α from linktestfield-islinkvariation .1) gives H_h(W_α) =
  Q(W_α) + h∫‖W_α‖²; sum (Finset.sum_add_distrib, Finset.mul_sum); the two sum children give −(k−2)E and
  k(1−B) − (k−1)(B−S); ring. (Stage C wave 2a: glue scratch-elaborated; generalization to arbitrary h re-derived exact.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### shiftedjacobiform-zero-sum-orthonormalbasis
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.shiftedJacobiForm_zero_sum_orthonormalBasis
- prose: ∑_α Q(W_{b_α}) = −(k−2)E for a harmonic link (l.380–385): Q(V − K∘u) = Q(V) for a constant CLM K
  (−Δ(Ku) = |∇u|²Ku + Green); Rellich ∫|∇y|² = ∫|∇u|²y², y = ⟪b,u⟫; Q(Pb) = 3∫|∇u|²y² − E; ∑_α y_α² = 1.
- status: pending (non-leaf) · parents: [eq-all-sum-identity]
- children: [shiftedjacobiform-zero-linktestfield-unit, sum-integral-gradnormsq-mul-inner-sq-orthonormalbasis]
- sketch: ‖b α‖ = 1 (OrthonormalBasis.norm_eq_one) ⇒ Q(W_α) = 3M_α − E (unit child); Finset.sum_sub_distrib,
  ← Finset.mul_sum, ∑ const = (k+1)E; ∑ M_α = E (ONB child); 3E − (k+1)E = −(k−2)E by ring. (Stage C wave 3a: glue
  elaborated.) Polarized Jacobi form: expansion recommends NOT adding a public jacobiBilin def (only the diagonal
  invariance is consumed) — decided at the unit child's expansion.
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### shiftedjacobiform-zero-linktestfield-unit
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.shiftedJacobiForm_zero_linkTestField_unit
- prose: unit b, harmonic link: Q(W_b) = 3∫|∇u|²⟪b,u⟫² − E (l.380–385): (a) Jacobi invariance Q(V − K∘u) = Q(V) for a
  constant CLM K (−Δ(K∘homExt u) = |∇u|² K u on S^d + Green); (b) Rellich ∫|∇y|² = ∫|∇u|²y², y = ⟪b,u⟫; (c) pointwise
  |∇(Pb)|² = |∇y|² + y²|∇u|², ‖Pb‖² = 1 − y².
- status: pending (non-leaf) · parents: [shiftedjacobiform-zero-sum-orthonormalbasis, shiftedjacobiform-linktestfield-le]
- children: [jacobiform-zero-sub-clm-invariance, rellich-inner-link, contdiffon-homext-proj, gradnormsq-homext-proj,
  normsq-proj-unit, continuous-sphere-restrict, continuouson-gradinner, gradinner-self, integrable-sphere-of-continuous]
- sketch: K_b := (innerSL ū).smulRight b − (innerSL b).smulRight ū (inline, K_b x = ⟪ū,x⟫b − ⟪b,x⟫ū); W_b = Pb − K_b∘u
  (funext); invariance (V = Pb, hV from contdiffon-homext-proj) gives Q(W_b) = Q(Pb); pointwise integrand via
  gradnormsq-homext-proj and normsq-proj-unit = |∇y|² + 2|∇u|²y² − |∇u|²; split integrals (integrability from continuity);
  rellich-inner-link; ring. (Wave 4a: glue compiled green against sorried children.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### jacobiform-zero-sub-clm-invariance
- decl: HarmonicMap/Link/JacobiForm.lean:HarmonicMap.shiftedJacobiForm_zero_sub_CLM_comp
- prose: general (any d, k, constant CLM K, smooth harmonic link u, smooth V): Q(V − K∘u) = Q(V); the polarized form
  B(V, Ku) vanishes by Green + laplacian-homext-clm-comp-link; expand Q(V − Ku) = Q(V) − 2B(V,Ku) + Q(Ku).
- status: pending (non-leaf) · parents: [shiftedjacobiform-zero-linktestfield-unit]
- children: [shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, shiftedjacobiform-zero-clm-comp-self]
- sketch: rw [expand (A), bilin-vanish at W := V (B), comp-self (C)]; ring. (Wave 6a: glue elaborated, no own sorry.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### shiftedjacobiform-zero-sub-clm-expand
- decl: HarmonicMap/Link/JacobiForm.lean:HarmonicMap.shiftedJacobiForm_zero_sub_CLM_expand
- prose: Q(V − K u) = Q(V) + Q(K u) − 2B(V, K u) (no harmonicity): pointwise gradnormsq-sub and norm_sub_sq_real, then
  integral additivity.
- status: pending (non-leaf) · parents: [jacobiform-zero-sub-clm-invariance]
- children: [gradnormsq-sub, contdiffon-homext-clm-comp, continuouson-gradinner, gradinner-self, continuous-sphere-restrict,
  integrable-sphere-of-continuous, integrable-sphere-of-continuouson-density]
- sketch: homExt(V − Ku) = homExt V − homExt(Ku) (rfl); differentiability off 0 (hV, contdiffon-homext-clm-comp on
  hu.contDiffOn); gradnormsq-sub + norm_sub_sq_real pointwise; integrability of each density (continuity off 0 via
  continuouson-gradinner + gradinner-self; restrictions via continuous-sphere-restrict) ⇒ integral_add/sub; unfold
  shiftedJacobiForm; ring. (Route from the wave-6a expansion; glue to be compiled in Stage G.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### jacobiform-zero-clm-bilin-vanish
- decl: HarmonicMap/Link/JacobiForm.lean:HarmonicMap.jacobiForm_zero_CLM_bilin_vanish
- prose: ∫(⟨∇W, ∇(Ku)⟩ − |∇u|²⟪W, Ku⟫) = 0 for every smooth W (harmonic u): Green (f = Ku, g = W) +
  laplacian-homext-clm-comp-link + gradinner-comm.
- status: pending (non-leaf) · parents: [jacobiform-zero-sub-clm-invariance, shiftedjacobiform-zero-clm-comp-self, integral-inner-conformalfield-clm-comp]
- children: [sphere-green-identity, laplacian-homext-clm-comp-link, gradinner-comm, contdiffon-homext-clm-comp,
  continuouson-gradinner, integrable-sphere-of-continuouson-density, continuous-sphere-restrict,
  integrable-sphere-of-continuous, gradinner-self]
- sketch: ∫gradInner(homExt W)(homExt Ku) = ∫gradInner(homExt Ku)(homExt W) (gradinner-comm) = −∫⟪Δ homExt(Ku), W⟫
  (sphere-green-identity, smoothness from contdiffon-homext-clm-comp) = ∫|∇u|²⟪Ku, W⟫ (laplacian-homext-clm-comp-link
  pointwise on S^d); integral_sub with integrability from continuity (the |∇u|² factor rewritten as gradInner(homExt u)(homExt u) by gradinner-self so continuouson-gradinner applies); real_inner_comm; sub_self.
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### shiftedjacobiform-zero-clm-comp-self
- decl: HarmonicMap/Link/JacobiForm.lean:HarmonicMap.shiftedJacobiForm_zero_CLM_comp_self
- prose: Q(K∘u) = 0: bilin-vanish at W := K∘u, gradinner-self, real_inner_self_eq_norm_sq (integrand congruence).
- status: pending (non-leaf) · parents: [jacobiform-zero-sub-clm-invariance]
- children: [jacobiform-zero-clm-bilin-vanish, gradinner-self, contdiffon-homext-clm-comp]
- sketch: unfold shiftedJacobiForm (h = 0); integral_congr_ae to the bilin-vanish integrand at W = Ku (gradinner-self,
  ⟪x,x⟫ = ‖x‖²); the latter is 0.
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### gradnormsq-sub
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradNormSq_sub
- prose: |∇(f − g)|² = |∇f|² − 2⟨∇f,∇g⟩ + |∇g|² at a point of differentiability.
- status: proven · parents: [shiftedjacobiform-zero-sub-clm-expand] · audit: ac YES (2026-12-14 r1)

### contdiffon-homext-clm-comp
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.contDiffOn_homExt_CLM_comp
- prose: homExt u C^∞ off 0 ⇒ homExt(K∘u) C^∞ off 0 (homExt(K∘u) = K∘homExt u; ContDiff.comp_contDiffOn).
- status: proven · parents: [shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, shiftedjacobiform-zero-clm-comp-self, integral-gradnormsq-mul-inner-mul-inner, integral-inner-conformalfield-clm-comp, coeff-harmonicproj-one, harmonicproj-inner-const, hassum-degreecurrent, integral-currentpairing-clm-bounds, two-mul-integral-inner-mul-trace] · audit: ac YES (2026-12-14 r1)

### rellich-inner-link
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.rellich_inner_link
- prose: ∫|∇⟪b,u⟫|² = ∫|∇u|²⟪b,u⟫² (Green with f = g = y, gradinner-self, laplacian-homext-clm-comp-link with K = innerSL b).
- status: pending (non-leaf) · parents: [shiftedjacobiform-zero-linktestfield-unit, integral-gradnormsq-mul-inner-sq, integral-sq-inner-le, projection-mass-bounds, two-mul-projection-energy-le, integral-component-eq]
- children: [sphere-green-identity, gradinner-self, laplacian-homext-clm-comp-link]
- sketch: y := ⟪b, u⟫; homExt y = innerSL b ∘ homExt u (smooth: CLM ∘ hu.contDiffOn); Green (f = g = y) + gradinner-self:
  ∫|∇y|² = −∫ Δ(homExt y)·y; laplacian-homext-clm-comp-link (K = innerSL b): Δ homExt y = −|∇u|² y on S^d; integral_neg;
  ring. (Wave 6a: glue compiled EXIT 0, no warnings.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### laplacian-homext-clm-comp-link
- decl: HarmonicMap/Link/JacobiForm.lean:HarmonicMap.laplacian_homExt_CLM_comp_link
- prose: smooth harmonic link u, constant CLM K into any G: on S^d, Δ(homExt(K∘u)) = −|∇u|² • K u
  (homExt(K∘u) = K∘homExt u; ContDiffAt.laplacian_CLM_comp_left; harmonic eq; homExt u = u on S^d). Shared by
  jacobiform-zero-sub-clm-invariance and rellich-inner-link (declared ahead by the orchestrator, per the wave-4a expansion).
- status: proven · parents: [rellich-inner-link, jacobiform-zero-clm-bilin-vanish, integral-gradnormsq-mul-inner-mul-inner, integral-gradinner-link, scalarjacobibilin-const] · audit: ac YES (2026-12-14 r1)

### contdiffon-homext-proj
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.contDiffOn_homExt_proj
- prose: homExt(b − ⟪u,b⟫u) is C^∞ off 0 (ContDiffOn algebra over hu.contDiffOn).
- status: proven · parents: [shiftedjacobiform-zero-linktestfield-unit] · audit: ac YES (2026-12-14 r1)

### gradnormsq-homext-proj
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.gradNormSq_homExt_proj
- prose: on S^d, |∇(Pb)|² = |∇⟪b,u⟫|² + ⟪b,u⟫²|∇u|² (Leibniz; ⟪u, Du⟫ = 0 since ‖homExt u‖ = 1 off 0).
- status: proven · parents: [shiftedjacobiform-zero-linktestfield-unit] · audit: ac YES (2026-12-14 r1)

### normsq-proj-unit
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.normSq_proj_unit
- prose: ‖b‖ = 1 ⇒ ‖b − ⟪u,b⟫u‖² = 1 − ⟪b,u⟫² on S^d.
- status: proven · parents: [shiftedjacobiform-zero-linktestfield-unit, normsq-linktestfield-le] · audit: ac YES (2026-12-14 r1)

### sum-integral-gradnormsq-mul-inner-sq-orthonormalbasis
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.sum_integral_gradNormSq_mul_inner_sq_orthonormalBasis
- prose: ∑_α ∫|∇u|²⟪b_α,u⟫² = E (integral_finsetSum, Parseval OrthonormalBasis.sum_sq_inner_right, ‖u‖ = 1).
- status: proven · parents: [shiftedjacobiform-zero-sum-orthonormalbasis] · audit: ac YES (2026-12-14 r1)

### sum-integral-normsq-linktestfield-orthonormalbasis
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.sum_integral_normSq_linkTestField_orthonormalBasis
- prose: ∑_α ∫‖W_α‖² = k(1−B) − (k−1)(B−S) (no harmonicity): pointwise ∑‖W_α‖² = k − 2k⟪ū,u⟫ + B + (k−1)⟪ū,u⟫²
  (Parseval over the ONB, ‖u‖ = 1), then ∫1 = 1, ∫⟪ū,u⟫ = B, ∫⟪ū,u⟫² = S.
- status: pending (non-leaf) · parents: [eq-all-sum-identity]
- children: [sum-normsq-linktestfield-pointwise, integral-inner-sphereaverage, integrable-sphere-of-continuous,
  linktestfield-islinkvariation, continuous-sphere-restrict, isprobability-spheremeasure]
- sketch: swap ∑/∫ (integrands continuous on the compact sphere via continuous-sphere-restrict + linktestfield-islinkvariation
  .1 ⇒ integrable-sphere-of-continuous; integral_finsetSum); pointwise sum-normsq-linktestfield-pointwise with y = u ξ
  (‖u ξ‖ = 1), m = ū, card = k+1; integral linearity; σ.real univ = 1, ∫⟪ū,u⟫ = ‖ū‖² (integral-inner-sphereaverage);
  ring. (Wave 3a: glue elaborated green.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### sum-normsq-linktestfield-pointwise
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.sum_normSq_linkTestField_pointwise
- prose: finite-dimensional Parseval identity for ∑_α‖Pb_α − K_α y‖² (general F, ONB, unit y): (N−1) − 2(N−1)⟪m,y⟫ + ‖m‖² +
  (N−2)⟪m,y⟫², N = dim F.
- status: proven · parents: [sum-integral-normsq-linktestfield-orthonormalbasis] · audit: ac YES (2026-12-14 r1)

### integral-inner-sphereaverage
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.integral_inner_sphereAverage
- prose: ∫⟪ū,u⟫ dσ = ‖ū‖² (integral_inner, def of sphereAverage).
- status: proven · parents: [sum-integral-normsq-linktestfield-orthonormalbasis, integral-normsq-linktestfield-le] · audit: ac YES (2026-12-14 r1)

### sphere-inner-average-sq-le
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.sphere_integral_inner_average_sq_le
- prose: ∫⟪ū,u⟫² dσ ≤ ‖ū‖² for a sphere-valued link (Cauchy–Schwarz, ‖u‖ = 1, probability measure).
- status: proven · parents: [energy-le-three-c-d3, energy-le-four-c-d4] · audit: ac YES (2026-12-14 r1)

#### eq:defect subtree (energy-defect-ge)

### sphere-pythagoras
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.sphere_pythagoras
- prose: ∫‖u‖² − ‖ū‖² = ∫‖v‖² + ∫‖w‖² for u = ū + v + w (the paper's c = s + (c − s)).
- status: pending (non-leaf) · parents: [energy-defect-ge, energy-le-four-c-d4, fivespheredata-of-frames, moment-master-identity, integral-sq-inner-le, energy-splitting, integral-component-eq, residual-le-total, sum-height-eq]
- children: [isprobability-spheremeasure, firstharmonic-projection, firstharmonic-residual-moments,
  firstharmonic-inner-residual-zero, continuous-sphere-restrict, integrable-sphere-of-continuous]
- sketch: pointwise ‖ū+v+w‖² = ‖ū‖²+‖v‖²+‖w‖²+2⟪ū,v⟫+2⟪ū,w⟫+2⟪v,w⟫ (norm_add_sq_real, inner_add_left); every term
  continuous on the compact sphere ⇒ integrable (integrable-sphere-of-continuous); integral_add; ∫‖ū‖² = ‖ū‖²
  (probability); ∫⟪ū,v⟫ = ⟪ū,∫v⟫ = 0, ∫⟪ū,w⟫ = 0, ∫⟪v,w⟫ = 0 (three children); ring. (Wave 2b: glue elaborated green.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### integrable-sphere-of-continuous
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.integrable_sphere_of_continuous
- prose: a continuous function on the compact sphere subtype is integrable for the finite measure sphereMeasure
  (general target). Subsumes integrable-sphere-of-continuouson (= this ∘ continuous-sphere-restrict).
- status: proven · parents: [sphere-pythagoras, firstharmonic-inner-residual-zero, sum-integral-normsq-linktestfield-orthonormalbasis, shiftedjacobiform-zero-linktestfield-unit, shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, firstharmonic-projection, firstharmonic-residual-moments, spectral-gap, conformalfield-stress-sum, integral-gradnormsq-mul-inner-firstharmonic, integral-inner-mul-fderiv-gradnormsq, integral-normsq-conformalfield, shiftedjacobibilin-conformalfield, shiftedjacobibilin-conformalfield-linktestfield, sphere-integral-inner-mul-inner, sphere-sq-integral-mul-le, sq-integral-normsq-firstharmonic-le, sum-normsq-adjoint-eq-sphere-integral, sum-normsq-quadraticmoment-le, firstharmonic-inner, sphereaverage-inner, integral-sq-mul-normsq-linkresidual-le, moment-master-identity, integral-normsq-linktestfield-le, sphere-ladder-identity, firstharmonic-adjoint, inner-harmonicproj-angularderiv, axis-bounds, integral-sq-inner-le, normsq-firstharmonic-add-lt-of-orthogonal, projection-inequality, projection-mass-bounds, sq-linkenergy-le, two-mul-projection-energy-le, harmoniccomponentsq-inner, matched-trace-le, reducedbilin-average, sq-harmonic-pairing-le, sq-integral-mean-linear-le, sum-weight-conformalmass-le, weighted-quadratic-moments] · audit: ac YES (2026-12-14 r1)

### energy-split-firstharmonic
- decl: HarmonicMap/Sphere/Defect.lean:HarmonicMap.energy_split_firstHarmonic
- prose: E = d∫‖v‖² + ∫|∇w|² (ū constant; ∫|∇v|² = d∫‖v‖² and ∫⟨∇v,∇w⟩ = d∫⟪v,w⟫ = 0 via Green + λ₁ = d).
- status: pending (non-leaf) · parents: [energy-defect-ge, integral-gradnormsq-mul-inner-sq]
- children: [gradnormsq-const-add, gradnormsq-add, gradinner-self, continuouson-gradinner,
  integrable-sphere-of-continuouson-density, sphere-green-identity, laplacian-homext-linear,
  firstharmonic-inner-residual-zero, contdiffon-homext-of-contdiffon]
- sketch: off 0, homExt u = ū + (homExt v + homExt w); gradnormsq-const-add drops ū; gradnormsq-add (differentiability
  from contdiffon-homext-of-contdiffon) gives |∇v|² + 2⟨∇v,∇w⟩ + |∇w|²; densities continuous off 0 (continuouson-gradinner
  + gradinner-self) ⇒ integrable (integrable-sphere-of-continuouson-density); ∫|∇v|² = −∫⟪Δ homExt v, v⟫ = d∫‖v‖²
  (sphere-green-identity, laplacian-homext-linear); cross term = d∫⟪v,w⟫ = 0 (firstharmonic-inner-residual-zero); ring.
  (Wave 2b: glue elaborated green.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### gradnormsq-const-add
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradNormSq_const_add
- prose: |∇(c + f)|² = |∇f|² (fderiv_const_add).
- status: proven · parents: [energy-split-firstharmonic] · audit: ac YES (2026-12-14 r1)

### gradinner-self
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradInner_self
- prose: gradInner f f = gradNormSq f (real_inner_self_eq_norm_sq termwise).
- status: proven · parents: [energy-split-firstharmonic, shiftedjacobiform-zero-linktestfield-unit, sphere-dirichlet-parseval, shiftedjacobiform-zero-sub-clm-expand, shiftedjacobiform-zero-clm-comp-self, rellich-inner-link, jacobiform-zero-clm-bilin-vanish, firstharmonic-residual-moments, spectral-gap, shiftedjacobibilin-self, sphere-ladder-identity, integral-hessiannormsq, strainweight-spec, integral-gradnormsq-clm, reducedbilin-diag, reducedtrace-clm, reducedtrace-eq, scalarjacobibilin-self, scalarjacobiform-clm, integral-gradnormsq-mul-inner-eq-zero, integral-sum-sq-tangentialhessian, sq-harmonic-pairing-le] · audit: ac YES (2026-12-14 r1)

### integrable-sphere-of-continuouson-density
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.integrable_sphere_of_continuousOn
- prose: φ continuous on {0}ᶜ ⇒ ξ ↦ φ ξ integrable on S^d (used for the degree −2 gradient densities).
- status: proven · parents: [energy-split-firstharmonic, shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, spectral-gap, strain-trace-inequality, integrable-tensordensity, integral-hessiannormsq, sum-shiftedjacobiform-tensorfield, sum-integral-gradinner-conformalfield, integrable-gradinner-add-mul, integrable-mul-angularderiv, integral-gradnormsq-inner-clm, integral-mul-angularderiv, integral-wedgepairing-comm, reducedtrace-clm, reducedtrace-self, two-mul-integral-inner-mul-trace, projection-mass-bounds, two-mul-projection-energy-le, integral-gram-hessian-eq, integral-sum-sq-tangentialhessian, sq-integral-energy-laplacian-le] · audit: ac YES (2026-12-14 r1)

### firstharmonic-residual-moments
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.firstHarmonic_residual_moments
- prose: ∫w = 0 and ∫⟪ξ,a⟫•w = 0 for w = u − ū − v (exactly spectral-gap's h0, h1).
- status: pending (non-leaf) · parents: [energy-defect-ge, sphere-pythagoras, firstharmonic-inner-residual-zero]
- children: [firstharmonic-projection, sphere-inner-mean-zero, isprobability-spheremeasure, continuous-sphere-restrict,
  integrable-sphere-of-continuous, gradinner-self]
- sketch: continuous ⇒ integrable on the compact sphere subtype (integrable-sphere-of-continuous). Part 1: ∫(u − ū − v) = ū − ū − 0
  (integral_sub, integral_const + probability, firstharmonic-projection .1). Part 2: ∫⟪ξ,a⟫•u − (∫⟪ξ,a⟫)•ū − ∫⟪ξ,a⟫•v
  = X − 0 − X (sphere-inner-mean-zero, firstharmonic-projection .2). (Stage C wave 2b: glue elaborated green.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### firstharmonic-inner-residual-zero
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.firstHarmonic_inner_residual_zero
- prose: ∫⟪v, u − ū − v⟫ dσ = 0. Shared by sphere-pythagoras and energy-split-firstharmonic.
- status: pending (non-leaf) · parents: [sphere-pythagoras, energy-split-firstharmonic]
- children: [firstharmonic-residual-moments, continuous-sphere-restrict, integrable-sphere-of-continuous]
- sketch: v linear ⇒ v ξ = ∑ᵢ⟪eᵢ,ξ⟫ v eᵢ (stdOrthonormalBasis sum_repr'); ⟪v ξ, w ξ⟫ = ∑ᵢ⟪v eᵢ, ⟪eᵢ,ξ⟫•w ξ⟫;
  integrable (continuity + integrable-sphere-of-continuous); integral_finsetSum + integral_inner give
  ∑ᵢ⟪v eᵢ, ∫⟪ξ,eᵢ⟫•w⟫ = 0 by firstharmonic-residual-moments part 2. (Wave 2b: glue elaborated green; replaces the earlier
  double-integral plan via sphere-inner-moment.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### isprobability-spheremeasure
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.isProbabilityMeasure_sphereMeasure (now a global `instance`, 2026-12-14)
- status: proven · parents: [sphere-pythagoras, firstharmonic-residual-moments, firstharmonic-projection, sum-integral-normsq-linktestfield-orthonormalbasis, harmoniccomponentsq-zero-eq-zero, sphericalharmonic-dense, integral-normsq-linktestfield-le, sphere-bessel-one, exists-linear-mem, sphere-inner-sq-mul-inner-sq, strain-trace-inequality, degreecurrent-one, degreecurrent-zero, memlp-angularderiv, reducedtrace-self, axis-bounds, projection-mass-bounds, sq-linkenergy-le, energy-splitting, exists-harmonicproj-zero, isometry-or-initialbounds, reducedbilin-average, residual-le-total, sq-integral-mean-linear-le, sum-height-eq, sum-weight-conformalmass-le, weighted-quadratic-moments] · audit: ac YES (2026-12-14 r1)

### sphere-inner-mean-zero
- decl: HarmonicMap/Sphere/Moments.lean:HarmonicMap.sphere_inner_mean_zero
- prose: ∫⟪ξ,a⟫ dσ = 0. Port aid: roos-j/lean-spherical@f0dde64dcef87118c1d1dc9253e039da8f3f0482 :
  LeanSpherical/Auto/RadialFourierTransform.lean:154 map_unitSurfaceMeasure_linearIsometry (O(d)-invariance).
- status: proven · parents: [firstharmonic-residual-moments, firstharmonic-projection, harmonicpoly-integral-orthogonal, reducedbilin-average, sq-integral-mean-linear-le] · audit: ac YES (2026-12-14 r1)

### sphere-inner-moment
- decl: HarmonicMap/Sphere/Moments.lean:HarmonicMap.sphere_inner_moment
- prose: ∫⟪ξ,a⟫⟪ξ,b⟫ dσ = ⟪a,b⟫/(d+1). Same port aid as sphere-inner-mean-zero.
- status: proven · parents: [firstharmonic-projection, sum-normsq-adjoint-eq-sphere-integral, sphere-cubic-moment-sq-le-of-orthogonal, integral-inner-clm-sq, moment-master-identity, exists-linear-mem, sphere-inner-sq-mul-inner-sq, coeff-harmonicproj-one, degreecurrent-zero, axis-bounds, integral-sq-inner-le, weighted-quadratic-moments] · audit: ac YES (2026-12-14 r1)

### firstharmonic-projection
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.firstHarmonic_projection
- prose: ∫ v dσ = 0 and ∫⟪ξ,a⟫ v = ∫⟪ξ,a⟫ u for v = firstHarmonic u.
- status: pending (non-leaf) · parents: [sphere-pythagoras, firstharmonic-residual-moments]
- children: [firstharmonic-apply, continuous-sphere-restrict, sphere-inner-mean-zero, sphere-inner-moment,
  isprobability-spheremeasure, integrable-sphere-of-continuous]
- sketch: expand v ξ = (d+1)∫⟪η,ξ⟫u(η) (firstharmonic-apply; continuity from continuous-sphere-restrict); every integrand
  is continuous on the compact sphere subtype ⇒ integrable (σ finite: isprobability-spheremeasure). Part 1: Fubini
  (integral_integral_swap), inner ∫⟪η,ξ⟫dσ(ξ) = 0 (sphere-inner-mean-zero). Part 2: Fubini, inner ∫⟪ξ,a⟫⟪ξ,η⟫ =
  ⟪a,η⟫/(d+1) (sphere-inner-moment); (d+1)(d+1)⁻¹ = 1. (Stage C: glue scratch-elaborated green.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### firstharmonic-apply
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.firstHarmonic_apply
- prose: firstHarmonic u y = (dim E)•∫⟪ξ,y⟫•u ξ dσ for u continuous on the sphere (ContinuousLinearMap.integral_apply).
- status: proven · parents: [firstharmonic-projection, sphere-integral-inner-mul-inner, firstharmonic-inner, firstharmonic-adjoint, integral-sq-inner-le] · audit: ac YES (2026-12-14 r1)
- fill note (2026-12-14): signature defect found in /fill — the statement quantified over an arbitrary `[MeasureSpace E]`; without a Borel σ-algebra continuity does not give measurability, so integrals of the continuous integrands can be 0 and the identity fails (σ-algebra counterexample). Fixed by adding `[BorelSpace E]` (mirrors integral-tosphere-smul-spheremeasure); callers are at EuclideanSpace, where the instance resolves. ac re-checked by the fill verifier.

### continuous-sphere-restrict
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.continuous_sphere_restrict
- prose: homExt u continuous on {0}ᶜ ⇒ ξ ↦ u ξ continuous on the sphere subtype (homExt u = u on the sphere).
  (Orchestrator generalized the hypothesis from ContDiffOn to ContinuousOn.)
- status: proven · parents: [firstharmonic-projection, firstharmonic-residual-moments, firstharmonic-inner-residual-zero, sphere-pythagoras, sum-integral-normsq-linktestfield-orthonormalbasis, shiftedjacobiform-zero-linktestfield-unit, shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, spectral-gap, integral-gradnormsq-mul-inner-firstharmonic, integral-normsq-conformalfield, shiftedjacobibilin-conformalfield, shiftedjacobibilin-conformalfield-linktestfield, sphere-integral-inner-mul-inner, sq-integral-normsq-firstharmonic-le, energy-gram-le, sum-normsq-quadraticmoment-le, firstharmonic-inner, sphereaverage-inner, integral-sq-mul-normsq-linkresidual-le, moment-master-identity, integral-normsq-linktestfield-le, sphere-ladder-identity, axis-bounds, continuous-inner-const, integral-sq-inner-le, energy-mean-le, harmoniccomponentsq-inner, matched-trace-le, reducedbilin-average, sq-harmonic-pairing-le, sq-integral-mean-linear-le] · audit: ac YES (2026-12-14 r1)

### gradnormsq-add
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradNormSq_add
- status: proven · parents: [energy-split-firstharmonic] · audit: ac YES (2026-12-14 r1)

### laplacian-homext-linear
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.laplacian_homExt_linear
- prose: Δ(homExt L) ξ = −(dim E − 1) L ξ on the unit sphere (λ₁ = d, l.303).
- status: proven · parents: [energy-split-firstharmonic, integral-gradnormsq-mul-inner-mul-inner, sphere-integral-fderiv-homext-apply, integral-gradnormsq-clm, integral-gradnormsq-inner-clm, integral-gradnormsq-mul-inner-eq-zero] · audit: ac YES (2026-12-14 r1)

#### spectral-gap subtree

### spectral-gap
- decl: HarmonicMap/Sphere/SpectralGap.lean:HarmonicMap.spectral_gap
- prose: λ₂ = 2(d+1) gap: g ⊥ {1, ξᵢ} ⇒ 2(d+1)∫‖g‖² ≤ ∫|∇g|² (l.324–339). General d, finite-dim target.
- status: pending (non-leaf) · parents: [energy-defect-ge]
- children: [spectral-gap-scalar, gradnormsq-homext-component-sum, continuous-sphere-restrict,
  integrable-sphere-of-continuous, integrable-sphere-of-continuouson-density, continuouson-gradinner, gradinner-self]
- sketch: b := stdOrthonormalBasis ℝ F, gᵢ := ⟪g ·, bᵢ⟫ (homExt gᵢ = ⟪homExt g ·, bᵢ⟫ by rfl; smooth by
  ContDiffOn.inner). h0, h1 transfer through ContinuousLinearMap.integral_comp_comm (innerSL). spectral-gap-scalar per i,
  sum (Finset.sum_le_sum); ∑ᵢ∫|∇gᵢ|² = ∫|∇g|² by gradnormsq-homext-component-sum + integral_finsetSum;
  ∑ᵢ∫gᵢ² = ∫‖g‖² by OrthonormalBasis.sum_sq_norm_inner_right. Integrability side conditions (integral_comp_comm and
  integral_finsetSum both need them): g, ⟪ξ, a⟫ • g and gᵢ² are continuous on S^d (continuous-sphere-restrict from
  hg.continuousOn), hence integrable (integrable-sphere-of-continuous); gradNormSq(homExt gᵢ) = gradInner(homExt gᵢ)(homExt gᵢ)
  (gradinner-self) is continuous on {0}ᶜ (continuouson-gradinner, isOpen_compl_singleton), hence integrable on S^d
  (integrable-sphere-of-continuouson-density).
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### spectral-gap-scalar
- decl: HarmonicMap/Sphere/SpectralGap.lean:HarmonicMap.spectral_gap_scalar
- prose: scalar λ₂ gap, general d — THE spherical-harmonic engine.
- status: pending (non-leaf) · parents: [spectral-gap, residualexcess-nonneg]
- children: [spherical-harmonic-finitedimensional, sphere-l2-parseval, sphere-dirichlet-parseval,
  harmoniccomponentsq-zero-eq-zero, harmoniccomponentsq-one-eq-zero, harmoniccomponentsq-nonneg, sphericaleigenvalue-ge]
- sketch: a j := ‖Π_j g‖². sphere-l2-parseval: HasSum a (∫g²); sphere-dirichlet-parseval: HasSum (λ_j a j) (∫|∇g|²);
  a 0 = a 1 = 0 (h0, h1); a j ≥ 0; λ_j ≥ 2(d+1) for j ≥ 2 ⇒ termwise 2(d+1) a j ≤ λ_j a j; hasSum_le with
  HasSum.mul_left. (Stage C wave 2a: glue scratch-elaborated with no own sorry.)
- design (expansion agent, accepted): Π_j / λ_j / ‖Π_j g‖² defined in our Defs on the pinned Mathlib (route B); the only
  genuinely hard import (L² completeness) is localized in sphere-l2-parseval, where porting TauCeti's measure-agnostic
  completeness vs rebuilding via Stone–Weierstrass + Fischer is decided at its expansion. Not a MATH CHOICE (same statement).
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### spherical-harmonic-finitedimensional
- decl: HarmonicMap/Defs/Harmonics.lean:HarmonicMap.sphericalHarmonic.instFiniteDimensional
- prose: FiniteDimensional ℝ (sphericalHarmonic d j) (image of the finite-dimensional degree-j homogeneous polynomials);
  supplies HasOrthogonalProjection for Π_j. An `instance` with a leaf body.
- status: proven · parents: [spectral-gap-scalar, sphere-l2-parseval, sphere-dirichlet-parseval, harmoniccomponentsq-zero-eq-zero, harmoniccomponentsq-one-eq-zero, sphere-dirichlet-eigencomponent, degreecurrent-zero, degreestep-ae-eq-pderiv, degreestep-mem, harmonicproj-inner-const, harmonicproj-inner-degreepart, harmonicproj-of-ae-eq, hassum-inner-harmonicproj-angularderiv, hassum-inner-starprojection, inner-degreestep-left, inner-harmonicproj-eq-integral, inner-spheremul-split, ladder-polar, harmoniccomponentsq-one, hassum-inner-harmonicproj] · audit: ac YES (2026-12-14 r1)

### sphere-l2-parseval
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphere_l2_parseval
- prose: HasSum (j ↦ ‖Π_j g‖²) (∫g²) for smooth g on S^d: orthogonality of distinct degrees (eigenvalue bridge + Green)
  and L² completeness of spherical harmonics (TauCeti port or Stone–Weierstrass + Fischer), assembled as IsHilbertSum.
- port aid: TauCetiProject/TauCeti@0cbc0c7478bfe63a61e0380dde483d6e9017c1c2 : Analysis/MvPolynomial/Sphere.lean:511
  eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero (finite Borel measure; fits sphereMeasure).
- status: pending (non-leaf) · parents: [spectral-gap-scalar, integral-currentpairing-clm-bounds, summable-mul-harmoniccomponentsq, hassum-degree-tail]
- children: [memlp-sphere-of-continuouson, sphericalharmonic-orthogonal, sphericalharmonic-dense,
  spherical-harmonic-finitedimensional, norm-sq-tolp-integral, hassum-norm-sq-orthogonalprojection]
- sketch: f := toLp of g|_S (memlp-sphere-of-continuouson); ‖Π_j g‖² = ‖orthogonalProjectionOnto f‖² (unfold the dite);
  ∫g² = ‖f‖² (norm-sq-tolp-integral); hassum-norm-sq-orthogonalprojection with the orthogonal family
  (sphericalharmonic-orthogonal), dense span (sphericalharmonic-dense), completeness of each piece
  (spherical-harmonic-finitedimensional). (Wave 3b: glue elaborated, needs maxHeartbeats 1000000 for Lp instance search.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### memlp-sphere-of-continuouson
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.memLp_sphere_of_continuousOn_homExt
- prose: homExt g continuous off 0 ⇒ g|_S ∈ L²(σ) (bounded continuous on a compact space, finite measure).
- status: proven · parents: [sphere-l2-parseval, sphere-dirichlet-parseval, harmoniccomponentsq-zero-eq-zero, harmoniccomponentsq-one-eq-zero, sphere-cubic-moment-sq-le, sphere-cubic-moment-sq-le-of-orthogonal, exists-class-with-moments, coeff-harmonicproj-one, harmonicproj-inner-const, hassum-inner-harmonicproj-angularderiv, inner-harmonicproj-angularderiv-poly, exists-harmonicproj-zero, harmonic-energy-le-stressmass, harmoniccomponentsq-one, hassum-inner-harmonicproj] · audit: ac YES (2026-12-14 r1)

### sphericalharmonic-orthogonal
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphericalHarmonic_orthogonalFamily
- prose: OrthogonalFamily of the degree-j harmonic subspaces: eigenvalue bridge Δ(homExt P) = −λ_j P on S^d + symmetric
  extrinsic Green ⇒ (λ_i − λ_j)⟪Y_i,Y_j⟫ = 0; the only coincidence λ_i = λ_j, i ≠ j is d = 0, {i,j} = {0,1}
  (handled by ∫⟪ξ,a⟫ = 0).
- status: pending (non-leaf) · parents: [sphere-l2-parseval, sphere-dirichlet-parseval, sphere-harmonicladder, hassum-inner-starprojection]
- children: [harmonicpoly-integral-orthogonal, inner-eq-integral-of-aeeq]
- sketch: orthogonalFamily_iff_pairwise; Submodule.isOrtho_span reduces to generators u =ᵐ P|_S, v =ᵐ Q|_S;
  inner-eq-integral-of-aeeq turns ⟪u,v⟫ into ∫PQ dσ; harmonicpoly-integral-orthogonal. (Wave 5a: glue elaborated.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### harmonicpoly-integral-orthogonal
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.harmonicPoly_integral_orthogonal
- prose: P, Q harmonic homogeneous of degrees i ≠ j ⇒ ∫_{S^d} PQ dσ = 0: Green both ways + eigenvalue bridge give
  (λ_i − λ_j)∫PQ = 0; λ_i = λ_j forces d = 0, {i,j} = {0,1} (sphericaleigenvalue-eq-imp), where ∫ const·⟪ξ,a⟫ = 0.
- status: pending (non-leaf) · parents: [sphericalharmonic-orthogonal, sphere-ladder-identity, sq-harmonic-pairing-le]
- children: [contdiffon-homext-evalpoly, laplacian-homext-harmonic-poly, sphere-green-identity, gradinner-comm,
  sphericaleigenvalue-eq-imp, sphere-inner-mean-zero, evalpoly-homogeneous-zero-const, evalpoly-homogeneous-one-linear]
- sketch: P̂, Q̂ := eval of P, Q; homExt P̂, homExt Q̂ are C^∞ off 0 (contdiffon-homext-evalpoly). Green (sphere-green-identity)
  on (P̂,Q̂) and the eigenvalue bridge (laplacian-homext-harmonic-poly) give ∫ gradInner(homExt P̂)(homExt Q̂) = λ_i·I,
  I := ∫ P̂Q̂ dσ; symmetrically on (Q̂,P̂) it is λ_j·I; gradinner-comm under integral_congr_ae equates the two, so
  (λ_i − λ_j) I = 0. If λ_i ≠ λ_j, I = 0. Else sphericaleigenvalue-eq-imp gives d = 0, {i,j} = {0,1}: one factor is a
  constant c (evalpoly-homogeneous-zero-const), the other ⟪ξ,a⟫ (evalpoly-homogeneous-one-linear), and
  I = c ∫⟪ξ,a⟫ = 0 (sphere-inner-mean-zero). Expansion glue test-compiled with all children as sorry
  (`.blueprint/stageC-harmonicpoly-integral-orthogonal.json`).
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### evalpoly-homogeneous-zero-const
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.evalPoly_homogeneous_zero_const
- prose: a homogeneous polynomial of degree 0 evaluates to a constant (Mathlib totalDegree_zero_iff_isHomogeneous +
  totalDegree_eq_zero_iff_eq_C + eval_C; no single Mathlib lemma). Also usable for sphericalharmonic-zero-eq-span-one.
- status: proven · parents: [harmonicpoly-integral-orthogonal, sphere-cubic-moment-sq-le-of-orthogonal, sphere-inner-sq-mul-inner-sq, inner-tolp-eq-zero-of-zero, degreecurrent-zero, exists-harmonicproj-zero] · audit: ac YES (2026-12-14 r1)

### evalpoly-homogeneous-one-linear
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.evalPoly_homogeneous_one_linear
- prose: a homogeneous polynomial of degree 1 evaluates to ξ ↦ ⟪ξ, a⟫ with a i = coeff (single i 1) Q (Mathlib
  homogeneousSubmodule_one_eq_span_X + PiLp.inner_apply; no ready statement). Also usable for sphericalharmonic-one-eq-linear.
- status: proven · parents: [harmonicpoly-integral-orthogonal, inner-tolp-eq-zero-of-one, degreestep-zero-ae-eq] · audit: ac YES (2026-12-14 r1)

### inner-eq-integral-of-aeeq
- decl: HarmonicMap/Analysis/L2Parseval.lean:HarmonicMap.inner_eq_integral_of_aeeq
- prose: ⟪u, v⟫_{L²} = ∫ f g for a.e. representatives f, g (L2.inner_def + integral_congr_ae).
- status: proven · parents: [sphericalharmonic-orthogonal, sphere-cubic-moment-sq-le-of-orthogonal, cubic-aux-moment, exists-linear-mem, inner-tolp-eq-zero-of-one, sphere-inner-sq-mul-inner-sq, spheremul-mem-of-succ, spheremul-symm, exists-class-with-moments, inner-tolp-eq-zero-of-zero, coeff-harmonicproj-one, degreecurrent-one, degreecurrent-zero, hassum-inner-harmonicproj-angularderiv, inner-degreestep-eq-integral, inner-harmonicproj-angularderiv-poly, inner-harmonicproj-eq-integral, exists-harmonicproj-zero, harmonic-energy-le-stressmass, hassum-inner-harmonicproj] · audit: ac YES (2026-12-14 r1)

### sphericaleigenvalue-eq-imp
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphericalEigenvalue_eq_imp
- prose: i ≠ j, λ_i = λ_j ⇒ d = 0 ∧ i + j = 1 ((i−j)(i+j+d−1) = 0).
- status: proven · parents: [harmonicpoly-integral-orthogonal] · audit: ac YES (2026-12-14 r1)

### sphericalharmonic-dense
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphericalHarmonic_iSup_dense
- prose: (⨆_j Π_j).topologicalClosure = ⊤ in L²(S^d). Recommended route (expansion agent): rebuild on the pin —
  Stone–Weierstrass (polynomialFunctions_closure_eq_top' / subalgebra form) dense in C(S), ContinuousMap.toLp_denseRange
  dense in L², and the Fischer decomposition P = H + |x|²Q (|x|² = 1 on S) to write polynomial restrictions as sums of
  harmonic restrictions — porting only the Fischer leaf from TauCeti RingTheory/MvPolynomial/Harmonic.lean if needed.
- port aid: TauCetiProject/TauCeti@0cbc0c7478bfe63a61e0380dde483d6e9017c1c2 : Analysis/MvPolynomial/Sphere.lean:499
  topologicalClosure_iSup_map_toLp_harmonicSphereRestriction; RingTheory/MvPolynomial/Harmonic.lean fischerEquiv.
- status: pending (non-leaf) · parents: [sphere-l2-parseval, sphere-dirichlet-parseval, hassum-inner-starprojection]
- children: [sphere-restrict-separates-points, sphere-restrict-tolp-mem-isup, isprobability-spheremeasure]
- sketch: route B (rebuild on the pin). T := ContinuousMap.toLp 2 σ has dense range (ContinuousMap.toLp_denseRange; finite
  measure); Stone–Weierstrass (subalgebra_topologicalClosure_eq_top_of_separatesPoints + sphere-restrict-separates-points)
  makes the polynomial restrictions dense in C(S^d); DenseRange.topologicalClosure_map_submodule; their T-image ≤ ⨆_j Π_j
  (sphere-restrict-tolp-mem-isup); topologicalClosure_mono. (Wave 5a: glue compiled EXIT 0, maxHeartbeats 1000000.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### sphere-restrict-separates-points
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphereRestrict_range_separatesPoints
- prose: the coordinate restrictions separate points of S^d.
- status: proven · parents: [sphericalharmonic-dense] · audit: ac YES (2026-12-14 r1)

### sphere-restrict-tolp-mem-isup
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphereRestrict_toLp_mem_iSup
- prose: toLp(P|_S) ∈ ⨆_j Π_j for every polynomial P: homogeneous components; Fischer P = H + |x|²Q with H harmonic of the
  same degree; |x|² = 1 on S^d; induction on degree. Genuine leaf (Fischer may be ported).
- port aid: TauCetiProject/TauCeti@0cbc0c7478bfe63a61e0380dde483d6e9017c1c2 : RingTheory/MvPolynomial/Harmonic.lean fischerEquiv;
  Homogeneous/Basic.lean homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow.
- status: proven · parents: [sphericalharmonic-dense] · audit: ac YES (2026-12-14 r1)

### norm-sq-tolp-integral
- decl: HarmonicMap/Analysis/L2Parseval.lean:HarmonicMap.norm_sq_toLp_eq_integral
- prose: ‖toLp f‖² = ∫‖f‖² (L2.inner_def, MemLp.coeFn_toLp).
- status: proven · parents: [sphere-l2-parseval, sphere-bessel-one, exists-class-with-moments] · audit: ac YES (2026-12-14 r1)

### hassum-norm-sq-orthogonalprojection
- decl: HarmonicMap/Analysis/L2Parseval.lean:HarmonicMap.hasSum_norm_sq_orthogonalProjectionOnto
- prose: orthogonal family of complete subspaces with dense span ⇒ HasSum ‖Π_i x‖² ‖x‖² (IsHilbertSum.mkInternal,
  linearIsometryEquiv, lp.hasSum_norm).
- status: proven · parents: [sphere-l2-parseval] · audit: ac YES (2026-12-14 r1)

### sphere-dirichlet-parseval
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphere_dirichlet_parseval
- prose: HasSum (j ↦ λ_j‖Π_j g‖²) (∫|∇ homExt g|²): extrinsic eigenvalue bridge Δ(homExt P)(ξ) = −λ_j P(ξ) for harmonic
  homogeneous P of degree j (Δ(r^{−j}P) = −j(j+d−1) r^{−j−2}P via Euler), sphere-green-identity, L²-Parseval.
- status: pending (non-leaf) · parents: [spectral-gap-scalar, summable-mul-harmoniccomponentsq, hassum-degree-tail]
- children: [sphere-green-identity, gradinner-self, continuouson-laplacian-contdiffon, continuouson-homext-of-continuouson,
  memlp-sphere-of-continuouson, hassum-inner-orthogonalprojection, sphericalharmonic-orthogonal, sphericalharmonic-dense,
  spherical-harmonic-finitedimensional, sphere-dirichlet-eigencomponent]
- sketch: h := −Δ(homExt g)|_S ∈ L² (continuity off 0 via continuouson-laplacian-contdiffon + continuouson-homext-of-continuouson,
  memlp-sphere-of-continuouson); Green (f = g = g) + gradinner-self: ∫|∇g|² = ⟪toLp h, toLp g⟫; polarized Parseval
  (hassum-inner-orthogonalprojection with the orthogonal dense family) ⇒ HasSum ⟪Π_j h, Π_j g⟫ ⟪h, g⟫;
  sphere-dirichlet-eigencomponent: Π_j h = λ_j Π_j g ⇒ term = λ_j‖Π_j g‖². (Wave 3b: glue compiled EXIT 0; the expansion's
  gradInner_self_eq_gradNormSq was merged into the existing gradinner-self.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### continuouson-homext-of-continuouson
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.continuousOn_homExt_of_continuousOn
- prose: φ continuous on {0}ᶜ ⇒ homExt φ continuous on {0}ᶜ.
- status: proven · parents: [sphere-dirichlet-parseval] · audit: ac YES (2026-12-14 r1)

### hassum-inner-orthogonalprojection
- decl: HarmonicMap/Analysis/L2Parseval.lean:HarmonicMap.hasSum_inner_orthogonalProjectionOnto
- prose: polarized Parseval: ⟪x,y⟫ = ∑ᵢ⟪Πᵢx, Πᵢy⟫ for an orthogonal family of complete subspaces with dense span
  (general 𝕜). Advisory: hassum-norm-sq-orthogonalprojection is its diagonal.
- status: proven · parents: [sphere-dirichlet-parseval, hassum-inner-starprojection] · audit: ac YES (2026-12-14 r1)

### sphere-dirichlet-eigencomponent
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphere_dirichlet_eigencomponent
- prose: Π_j(−Δ homExt g|_S) = λ_j Π_j(g|_S): for generators Y = P|_S, ⟪−Δ homExt g, Y⟫ = ∫⟨∇g,∇Y⟩ = ⟪g, −Δ homExt Y⟫ =
  λ_j⟪g, Y⟫ (Green twice + eigenvalue bridge laplacian-homext-harmonic-poly), extended by linearity over the
  finite-dimensional span, then the orthogonal-projection characterization.
- status: pending (non-leaf) · parents: [sphere-dirichlet-parseval]
- children: [sphere-green-identity, gradinner-comm, laplacian-homext-harmonic-poly, contdiffon-homext-evalpoly,
  spherical-harmonic-finitedimensional]
- sketch: per generator P (harmonic, homogeneous of degree j): ∫(−Δ homExt g)·P̂ = λ_j ∫ g·P̂, by sphere-green-identity on
  (g,P̂) and (P̂,g) (smoothness of homExt P̂ from contdiffon-homext-evalpoly), gradinner-comm between them, and
  laplacian-homext-harmonic-poly. Then K := sphericalHarmonic d j has an orthogonal projection
  (spherical-harmonic-finitedimensional ⇒ complete); by map_sub/map_smul and orthogonalProjectionOnto_eq_zero_iff the goal is
  xh − λ_j•xg ∈ Kᗮ, proved by Submodule.span_induction over the generators with L2.inner_def + MemLp.coeFn_toLp turning the
  generator case into the per-generator identity. No new declaration; expansion glue compiled against the on-disk children
  (`.blueprint/stageC-sphere-dirichlet-eigencomponent.json`).
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### harmoniccomponentsq-zero-eq-zero
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.harmonicComponentSq_zero_eq_zero
- prose: ∫g = 0 ⇒ Π₀g = 0 (Π₀ = constants; orthogonalProjectionOnto_eq_zero_iff).
- status: pending (non-leaf) · parents: [spectral-gap-scalar]
- children: [sphericalharmonic-zero-eq-span-one, memlp-sphere-of-continuouson, spherical-harmonic-finitedimensional,
  isprobability-spheremeasure]
- sketch: MemLp from continuity; unfold the dite; ‖Π₀f‖² = 0 ⇔ Π₀f = 0 ⇔ f ∈ (Π₀)ᗮ; sphericalharmonic-zero-eq-span-one
  turns this into ⟪toLp 1, f⟫ = ∫g = 0 (L2.inner_def, coeFn_toLp). (Wave 3b: glue elaborated clean.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### sphericalharmonic-zero-eq-span-one
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphericalHarmonic_zero_eq
- prose: sphericalHarmonic d 0 = span{toLp 1} (degree-0 homogeneous polynomials are constants, automatically harmonic).
  The expansion's [IsFiniteMeasure σ] binder was dropped: isProbabilityMeasure_sphereMeasure is now a global instance.
- status: proven · parents: [harmoniccomponentsq-zero-eq-zero] · audit: ac YES (2026-12-14 r1)

### harmoniccomponentsq-one-eq-zero
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.harmonicComponentSq_one_eq_zero
- prose: ∫⟪ξ,a⟫g = 0 ∀a ⇒ Π₁g = 0 (Π₁ = linear forms).
- status: pending (non-leaf) · parents: [spectral-gap-scalar, weighted-pairing-nonneg]
- children: [memlp-sphere-of-continuouson, sphericalharmonic-one-eq-linear, spherical-harmonic-finitedimensional]
- sketch: MemLp from continuity; unfold the dite; ‖Π₁f‖² = 0 ⇔ f ∈ (Π₁)ᗮ; sphericalharmonic-one-eq-linear + span_induction
  reduce to ⟪⟪·,a⟫, f⟫ = ∫⟪ξ,a⟫ g = 0 (h1; L2.inner_def, coeFn_toLp). (Wave 3b: glue elaborated green.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### sphericalharmonic-one-eq-linear
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphericalHarmonic_one_eq
- prose: sphericalHarmonic d 1 = span of the a.e.-classes of the linear forms ξ ↦ ⟪ξ,a⟫ (degree-1 homogeneous polynomials are
  linear forms, automatically harmonic).
- status: proven · parents: [harmoniccomponentsq-one-eq-zero, exists-linear-mem, degreecurrent-zero] · audit: ac YES (2026-12-14 r1)

### harmoniccomponentsq-nonneg
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.harmonicComponentSq_nonneg
- status: proven · parents: [spectral-gap-scalar, summable-mul-harmoniccomponentsq, harmonic-energy-le-stressmass, tsum-degree-mul-le] · audit: ac YES (2026-12-14 r1)

### sphericaleigenvalue-ge
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphericalEigenvalue_ge
- prose: 2(d+1) ≤ j(j+d−1) for j ≥ 2 (nlinarith; equality at j = 2).
- status: proven · parents: [spectral-gap-scalar] · audit: ac YES (2026-12-14 r1)

### gradnormsq-homext-component-sum
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradNormSq_homExt_eq_sum_inner
- prose: |∇ homExt g|²(x) = ∑ᵢ |∇ homExt ⟪g, bᵢ⟫|²(x) for b = stdOrthonormalBasis ℝ F, where homExt g is differentiable.
- status: proven · parents: [spectral-gap] · audit: ac YES (2026-12-14 r1)

#### Green subtree (sphere-green-identity)

### sphere-green-identity
- decl: HarmonicMap/Sphere/Green.lean:HarmonicMap.sphere_green_identity
- prose: ∫ gradInner (homExt f)(homExt g) dσ = −∫ ⟪Δ(homExt f), g⟫ dσ on S^d (extrinsic Green, general d, ℝ-valued
  integrands so no completeness of F needed).
- status: pending (non-leaf) · parents: [energy-split-firstharmonic, sphere-integral-laplacian-zero, sphere-dirichlet-parseval, jacobiform-zero-clm-bilin-vanish, rellich-inner-link, harmonicpoly-integral-orthogonal, sphere-dirichlet-eigencomponent, integral-gradnormsq-mul-inner-mul-inner, integral-normsq-conformalfield, shiftedjacobibilin-conformalfield, sphere-integral-fderiv-homext-apply, sphere-ladder-identity, integral-gradinner-link, integral-gradnormsq-clm, integral-gradnormsq-inner-clm, scalarjacobibilin-const, integral-gradient-laplacian, integral-gradnormsq-mul-inner-eq-zero, integral-gram-hessian-eq, integral-sum-sq-tangentialhessian, sq-harmonic-pairing-le]
- children: [exists-radial-cutoff-pos, wholespace-green-cutoff, gradinner-homext-cutoff,
  integral-radial-smul-homogeneous-negtwo, continuouson-gradinner, gradinner-homext-smul,
  continuouson-laplacian-contdiffon, laplacian-homext-smul, homext-smul-eq]
- sketch: η from exists-radial-cutoff-pos, κ := ∫ r^d r⁻² η > 0. wholespace-green-cutoff: ∫ gradInner(homExt f)(η‖·‖•homExt g)
  = −∫⟪Δ homExt f, η‖·‖•homExt g⟫. LHS: gradinner-homext-cutoff (a.e., {0} null) then
  integral-radial-smul-homogeneous-negtwo (continuouson-gradinner, gradinner-homext-smul) = κ·A. RHS: pull η out,
  splitter with H₂ = ⟪Δ homExt f, homExt g⟫ (continuouson-laplacian-contdiffon, laplacian-homext-smul + homext-smul-eq)
  = κ·B. Cancel κ; homExt g = g on the sphere; rescale toSphere → sphereMeasure. (Stage C: glue scratch-elaborated.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### sphere-integral-laplacian-zero
- decl: HarmonicMap/Sphere/Green.lean:HarmonicMap.sphere_integral_laplacian_zero
- prose: ∫ Δ(homExt g) dσ = 0.
- status: pending (non-leaf) · parents: [orthogonal-of-affine] · children: [sphere-green-identity]
- sketch: for e ∈ F apply sphere-green-identity with (f, g) := (g, fun _ => e): the gradient of a constant is 0, so
  ∫⟪Δ(homExt g), e⟫ = 0 for every e; move the inner product out of the integral (`integral_inner`); conclude
  ∫ Δ(homExt g) = 0 via Mathlib integral_eq_zero_of_forall_integral_inner_eq_zero (for incomplete F the Bochner
  integral is 0 by definition). No integrability child is needed: case-split on CompleteSpace F (else
  integral_of_not_completeSpace) and on Integrable (else integral_undef); in the remaining case apply
  integral_eq_zero_of_forall_integral_inner_eq_zero (two auditors compiled this route from the sole child).
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### exists-radial-cutoff-pos
- decl: HarmonicMap/Sphere/Polar.lean:HarmonicMap.exists_radial_cutoff_pos
- prose: ∃ η smooth, compactly supported in (0,∞), with ∫_{r>0} r^d r⁻² η(r) dr > 0 (a ContDiffBump on [1,2]).
- status: proven · parents: [sphere-green-identity] · audit: ac YES (2026-12-14 r1)

### wholespace-green-cutoff
- decl: HarmonicMap/Sphere/Green.lean:HarmonicMap.wholeSpace_green_cutoff
- prose: whole-space Green on ℝ^{d+1} against η(‖x‖)•homExt g, η supported away from 0 (Mathlib
  integral_bilinear_fderiv_right_eq_neg_left_of_integrable per direction + laplacian_eq_iteratedFDeriv_stdOrthonormalBasis).
- status: proven · parents: [sphere-green-identity] · audit: ac YES (2026-12-14 r1)

### gradinner-homext-cutoff
- decl: HarmonicMap/Sphere/Green.lean:HarmonicMap.gradInner_homExt_cutoff
- prose: gradInner (homExt f)(η‖·‖•homExt g) x = η‖x‖·gradInner (homExt f)(homExt g) x for x ≠ 0 (cross term has
  D(homExt f)(x) x = 0; uses fderiv-homext-radial-zero).
- status: proven · parents: [sphere-green-identity] · audit: ac YES (2026-12-14 r1)

### integral-radial-smul-homogeneous-negtwo
- decl: HarmonicMap/Sphere/Polar.lean:HarmonicMap.integral_radial_smul_homogeneousNegTwo
- prose: ∫ η(‖x‖)H(x) dx = (∫_{r>0} r^d r⁻² η) · ∫_{S^d} H d(volume.toSphere) for H continuous on {0}ᶜ and homogeneous of
  degree −2 (general d; shared polar splitter, intended also for second-variation-separation).
- citation aid: HarmonicMap/Port/Polar.lean integral_polar, integral_ioiPow, integrable_polar_prod (ported, proven).
- status: proven · parents: [sphere-green-identity] · audit: ac YES (2026-12-14 r1)

### continuouson-gradinner
- decl: HarmonicMap/Calculus/Continuity.lean:HarmonicMap.continuousOn_gradInner
- status: proven · parents: [sphere-green-identity, energy-split-firstharmonic, shiftedjacobiform-zero-linktestfield-unit, shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, spectral-gap, shiftedjacobibilin-conformalfield, integrable-tensordensity, sum-shiftedjacobiform-tensorfield, sum-integral-gradinner-conformalfield, integrable-gradinner-add-mul, integral-gradnormsq-inner-clm, integral-gram-hessian-eq] · audit: ac YES (2026-12-14 r1)

### continuouson-laplacian-contdiffon
- decl: HarmonicMap/Calculus/Continuity.lean:HarmonicMap.continuousOn_laplacian_of_contDiffOn
- prose: Δf continuous on an open set where f is C^∞ (no Mathlib lemma at the pin: grep of Laplacian.lean / Harmonic/*).
- status: proven · parents: [sphere-green-identity, sphere-dirichlet-parseval, shiftedjacobibilin-conformalfield] · audit: ac YES (2026-12-14 r1)

### gradinner-homext-smul
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.gradInner_homExt_homExt_smul
- prose: polarized r⁻² scaling of gradInner for degree-0 extensions (companion of gradnormsq-homext-smul).
- status: proven · parents: [sphere-green-identity] · audit: ac YES (2026-12-14 r1)

### laplacian-homext-smul
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.laplacian_homExt_smul
- prose: Δ(homExt f)(r x) = r⁻² Δ(homExt f)(x) (dilation law; Mathlib PR #43604 laplacian_comp_smul is unmerged at the pin).
- status: proven · parents: [sphere-green-identity, fderiv-homext-laplacian] · audit: ac YES (2026-12-14 r1)

### homext-smul-eq
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.homExt_smul_eq
- prose: homExt U (r•x) = homExt U x for r > 0.
- status: proven · parents: [sphere-green-identity, second-variation-separation] · audit: ac YES (2026-12-14 r1)

#### Rigidity subtree (orthogonal-of-affine)

### normsq-apply-of-affine-unit
- decl: HarmonicMap/Link/AffineEnergy.lean:HarmonicMap.normSq_apply_of_affine_unit
- prose: ‖b + Aξ‖ = 1 on the sphere ⇒ ‖Aξ‖² = 1 − ‖b‖² there (antipodal + parallelogram law, l.351).
- status: proven · parents: [orthogonal-of-affine] · audit: ac YES (2026-12-14 r1)

### inner-apply-of-normsq-sphere
- decl: HarmonicMap/Link/AffineEnergy.lean:HarmonicMap.inner_apply_of_normSq_sphere
- prose: ‖Aξ‖² = c on the unit sphere ⇒ ⟪Ax,Ay⟫ = c⟪x,y⟫ (homogeneity + polarization).
- status: proven · parents: [orthogonal-of-affine] · audit: ac YES (2026-12-14 r1)

### gradnormsq-homext-affine
- decl: HarmonicMap/Link/AffineEnergy.lean:HarmonicMap.gradNormSq_homExt_affine
- prose: u = b + Aξ on S^d with A c-conformal ⇒ |∇u|² = c(dim E − 1) on S^d (l.351–352).
- citation aid: DG@260d78bd Radial.lean fderiv_normalize_apply.
- status: proven · parents: [orthogonal-of-affine] · audit: ac YES (2026-12-14 r1)

### exists-transpose-mul-self-of-isometry
- decl: HarmonicMap/LinearAlgebra/Isometry.lean:HarmonicMap.exists_transpose_mul_self_of_isometry
- prose: an inner-product-preserving L : ℝⁿ → ℝᵐ is toEuclideanLin M with MᵀM = 1 (REUSE gap item 7; Mathlib aids
  Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.isometryOfInner).
- status: proven · parents: [orthogonal-of-affine] · audit: ac YES (2026-12-14 r1)

#### Shared helpers

(The early shared node integrable-sphere-of-continuouson was REMOVED 2026-12-14: superseded by integrable-sphere-of-continuous
+ continuous-sphere-restrict, cited by no expansion. Likewise the helper sphereRestrict_apply was dropped before
materialization as glue-unreachable; /fill may re-add it privately.)

### laplacian-homext-harmonic-poly
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.laplacian_homExt_harmonicPoly
- prose: eigenvalue bridge: P harmonic homogeneous of degree j ⇒ Δ(homExt P)(ξ) = −λ_j P(ξ) on S^d (homExt P = r^{−j}P off 0,
  Δ(r^{−j}P) = −j(j+d−1) r^{−j−2}P by Euler; main.tex l.327–329). j = 1 case is laplacian-homext-linear.
- status: proven · parents: [harmonicpoly-integral-orthogonal, sphere-dirichlet-eigencomponent, sphere-ladder-identity, sq-harmonic-pairing-le]
  · audit: ac YES (2026-12-14 r1)

### contdiffon-homext-evalpoly
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.contDiffOn_homExt_evalPoly
- prose: homExt of a polynomial restriction is C^∞ off 0 (contdiffon-homext-of-contdiffon ∘ polynomial smoothness).
- status: proven · parents: [harmonicpoly-integral-orthogonal, sphere-dirichlet-eigencomponent, sphere-ladder-identity, inner-harmonicproj-angularderiv-poly, sq-harmonic-pairing-le] · audit: ac YES (2026-12-14 r1)

### gradinner-comm
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradInner_comm
- prose: gradInner f g = gradInner g f (real_inner_comm termwise).
- status: proven · parents: [jacobiform-zero-clm-bilin-vanish, harmonicpoly-integral-orthogonal, sphere-dirichlet-eigencomponent, integral-gradnormsq-mul-inner-mul-inner, sphere-integral-fderiv-homext-apply, reducedbilin-comm, shiftedjacobibilin-comm] · audit: ac YES (2026-12-14 r1)

# Headline 2 — smooth `th:main`, n = 5

**Goal (verbatim):** Prove `main_n5` in HarmonicMap/Statement.lean (frozen) via `link_of_homogeneous` and
`link_classification_d4` (main.tex pr:low, case d = 4: eq:conformal, eq:stress, Cauchy–Schwarz, final polynomial
inequality). Reuse the existing d-general infrastructure.

**Phase 1 complete:** 2026-12-16. 38 new nodes (14 leaf, 24 non-leaf with compiled glue); the 14 `sorry`s on disk are exactly the
leaves. One audit round, 96 verdicts, 0 BLOCKING, 0 ADVISORY (`wf_70586c11-e49`).

**Phase 2 complete:** 2026-12-17. All 14 leaves proven, no `sorry` in `HarmonicMap/`; `#print axioms` of `main_n5` and of every node shows
only `propext`, `Classical.choice`, `Quot.sound` (`.blueprint/axiomsAll.lean`). No statement changed (`.blueprint/sigSweep.sh 96b6ffa`).

**Headline:** `decl: HarmonicMap/Statement.lean:HarmonicMap.main_n5` (frozen; so is
`HarmonicMap/Statement.lean:HarmonicMap.link_classification_d4`, approved 2026-12-16). **Started:** 2026-12-16, branch
`n5-statements`, same pin. Conventions: those pinned above; the children lists below were read off the compiled proofs.
Nodes of the first tree (all proved) are reused as children without being restated.

New definitions (in `HarmonicMap/Defs/`): `conformalField u a = D(homExt u)(·) a` (Z_a, main.tex l.363);
`shiftedJacobiBilin h u V W = ∫ (⟨dV,dW⟩ + (h − |∇u|²)⟨V,W⟩)` (H(V,W), main.tex l.288).

Decisions: `d ≠ 2` (not `2 < d`) in the second form of eq:conformal; arbitrary shift h and direction a; directions
`Aᵗ b_α` instead of singular bases; eq:stress through Green's identity with the test field ⟨x,a⟩Z_a instead of the stress
tensor. Provenance (Stage B, run `wf_0a48a193-09b`): eq:conformal 3 independent decompositions, eq:stress 3 (two by the Green
route, one by the stress tensor), link-classification-d4 2 agents + the orchestrator (a third agent copied the orchestrator's
draft and is not counted).

### main-n5
- decl: HarmonicMap/Statement.lean:HarmonicMap.main_n5
- prose: Smooth th:main (1) for n = 5, k = 4 (FROZEN): a nonconstant smooth stable harmonic U : ℝ⁵\{0} → S⁴, homogeneous of degree zero, is x ↦ A(x/|x|) with AᵀA = 1.
- status: pending · parents: []
- children: [link-classification-d4, link-of-homogeneous]
- sketch: link_of_homogeneous 4 4 gives IsStableLink 4 4 U; rescale by ‖x‖⁻¹ to move nonconstancy and the conclusion between ℝ⁵\{0} and S⁴; apply link_classification_d4.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### link-classification-d4
- decl: HarmonicMap/Statement.lean:HarmonicMap.link_classification_d4
- prose: pr:low for d = k = 4 (FROZEN; main.tex l.404–435): a nonconstant smooth link S⁴ → S⁴ satisfying eq:link is ξ ↦ Aξ with AᵀA = 1.
- status: pending · parents: [main-n5]
- children: [defect-pos, energy-le-four-c-d4, eq-affine-of-energy-le, orthogonal-of-affine, sphere-integral-normsq-one]
- sketch: c > 0 (defect-pos), E ≤ 4c (energy-le-four-c-d4), ∫|u|² = 1; equality in eq:defect gives u = ū + firstHarmonic u; orthogonal-of-affine gives A.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### energy-le-four-c-d4
- decl: HarmonicMap/Link/LowFour.lean:HarmonicMap.energy_le_four_c_d4
- prose: E ≤ 4(1 − |ū|²) for a stable link S⁴ → S⁴ with |ū| < 1 (main.tex l.411–434).
- status: pending · parents: [link-classification-d4]
- children: [conformalfield-stress-sum, energy-defect-ge, energy-le-of-pairing-d4, linktestfield-islinkvariation, eq-all-sum-identity, sphere-inner-average-sq-le, sphere-integral-normsq-one, sphere-pythagoras, sq-integral-normsq-firstharmonic-le, sq-integral-normsq-firstharmonic-le-pairing-d4, sum-normsq-adjoint-eq-sphere-integral]
- sketch: eq:defect gives 6(c−s) ≤ E−4c and s ≤ c; eq:all and stability give 0 ≤ H(W) ≤ 9c−2E; the pairing inequality, the summed stress identity with Σ|Aᵗb_α|² = 5s, and (4s)² ≤ E∫|∇u|²|v|² feed energy-le-of-pairing-d4.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### energy-le-of-pairing-d4
- decl: HarmonicMap/Link/LowFour.lean:HarmonicMap.energy_le_of_pairing_d4
- prose: LEAF. Real inequality closing pr:low, d = 4 (main.tex l.425–434): with 0 < c ≤ 1, s ≤ c, 6(c−s) ≤ E−4c, 0 ≤ H ≤ 9c−2E, N ≥ 0, 2N+3M = 5sE, (4s)² ≤ EM, s² ≤ (N/4)H one has E ≤ 4c. Compiled proof kept for /fill.
- status: proven · parents: [energy-le-four-c-d4]
- audit: ac YES (2026-12-16 r1)

### sq-integral-normsq-firstharmonic-le-pairing-d4
- decl: HarmonicMap/Link/LowFour.lean:HarmonicMap.sq_integral_normSq_firstHarmonic_le_pairing_d4
- prose: s² ≤ H(C)H(W) with H(C) = ‖C‖²/4, for C_α = Z_{Aᵗb_α}, W_α = W_{b_α}, d = k = 4 (main.tex l.417–424).
- status: pending · parents: [energy-le-four-c-d4]
- children: [conformalfield-islinkvariation, linktestfield-islinkvariation, shiftedjacobibilin-conformalfield, shiftedjacobibilin-conformalfield-linktestfield, shiftedjacobibilin-self, sq-sum-shiftedjacobibilin-le, sum-normsq-adjoint-eq-sphere-integral]
- sketch: Cauchy–Schwarz on families at h = 9/4; H(C_α,W_α) = |Aᵗb_α|²/5 and Σ|Aᵗb_α|² = 5s, so ΣH(C_α,W_α) = s; H(C_α) = ‖C_α‖²/4.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### shiftedjacobibilin-self
- decl: HarmonicMap/Link/JacobiBilin.lean:HarmonicMap.shiftedJacobiBilin_self
- prose: The diagonal of the polarized form is shiftedJacobiForm.
- status: pending · parents: [sq-integral-normsq-firstharmonic-le-pairing-d4, jacobi-gram-le-d5, reducedbilin-diag]
- children: [gradinner-self]
- sketch: gradInner f f = gradNormSq f and ⟪v,v⟫ = |v|² under the integral.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### shiftedjacobiform-add-smul
- decl: HarmonicMap/Link/JacobiBilin.lean:HarmonicMap.shiftedJacobiForm_add_smul
- prose: LEAF. H_h(W + tV) = H_h(W) + 2tH_h(V,W) + t²H_h(V) for smooth u, V, W.
- status: proven · parents: [sq-sum-shiftedjacobibilin-le]
- audit: ac YES (2026-12-16 r1)

### sq-sum-shiftedjacobibilin-le
- decl: HarmonicMap/Link/JacobiBilin.lean:HarmonicMap.sq_sum_shiftedJacobiBilin_le
- prose: Cauchy–Schwarz on finite families of tangent fields, at any shift h at which the form is nonnegative on tangent fields.
- status: pending · parents: [sq-integral-normsq-firstharmonic-le-pairing-d4, jacobi-gram-le-d5]
- children: [shiftedjacobiform-add-smul]
- sketch: 0 ≤ ΣH(W_i + tV_i) is a quadratic in t (shiftedjacobiform-add-smul); its discriminant is ≤ 0.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### inner-conformalfield-eq-zero
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.inner_conformalField_eq_zero
- prose: LEAF. u · Z_a = 0 on S^d (differentiate |homExt u|² = 1).
- status: proven · parents: [conformalfield-islinkvariation, exists-hessian-frame, inner-gramfield, sum-gradnormsq-tensorfield, sum-normsq-tensorfield, integral-currentpairing-self, sum-gradinner-rotation, exists-singular-values, sq-inner-conformalfield-le, integral-gram-hessian-eq]
- audit: ac YES (2026-12-16 r1)

### conformalfield-islinkvariation
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.conformalField_isLinkVariation
- prose: Z_a is an admissible link variation.
- status: pending · parents: [shiftedjacobibilin-conformalfield, integral-inner-conformalfield-clm-comp, shiftedjacobibilin-conformalfield-linktestfield, integral-normsq-conformalfield, sq-integral-normsq-firstharmonic-le-pairing-d4, jacobi-gram-le-d5, sum-normsq-quadraticmoment-le, integral-hessiannormsq, sum-shiftedjacobibilin-conformal, arraycolumn-islinkvariation]
- children: [contdiffon-conformalfield, contdiffon-homext-of-contdiffon, inner-conformalfield-eq-zero]
- sketch: Smoothness of the degree-0 extension from that of Z_a; tangency from inner-conformalfield-eq-zero.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### laplacian-homext-conformalfield
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.laplacian_homExt_conformalField
- prose: Linearized equation on S^d: Δ(homExt Z_a) = (d − 2 − |∇u|²)Z_a − (∂_a|∇U|²)u (main.tex l.390–395).
- status: pending · parents: [shiftedjacobibilin-conformalfield]
- children: [contdiffon-conformalfield, contdiffon-gradnormsq, fderiv-conformalfield-apply-self, gradient-comp-norm, homext-conformalfield, isharmonicmapon-homext-compl-zero, laplacian-fderiv-apply, laplacian-fun-smul, laplacian-norm]
- sketch: homExt Z_a = |x|Z_a near ξ; product rule with Δ|x| = d, ∇|x| = ξ, radial derivative −Z_a gives ΔZ_a + (d−2)Z_a; ΔZ_a = ∂_aΔU and ΔU = −|∇U|²U off 0; Leibniz.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### shiftedjacobibilin-conformalfield
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.shiftedJacobiBilin_conformalField
- prose: eq:conformal, first identity, any shift h, all d: H_h(Z_a,V) = (h − d + 2)∫Z_a·V for tangent V.
- status: pending · parents: [integral-inner-conformalfield-clm-comp, shiftedjacobibilin-conformalfield-linktestfield, sq-integral-normsq-firstharmonic-le-pairing-d4, jacobi-gram-le-d5, sum-integral-gradinner-conformalfield, sum-shiftedjacobibilin-conformal, sum-shiftedjacobibilin-conformal-rotation]
- children: [conformalfield-islinkvariation, contdiffon-gradnormsq, continuouson-gradinner, continuouson-laplacian-contdiffon, continuous-sphere-restrict, integrable-sphere-of-continuous, laplacian-homext-conformalfield, sphere-green-identity]
- sketch: Green moves the gradient pairing to −∫ΔZ_a·V; insert the linearized equation; the u-component dies against V.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### integral-inner-conformalfield
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.integral_inner_conformalField
- prose: ∫Z_a·b = d/(d+1)⟨Aa,b⟩, A = firstHarmonic u.
- status: pending · parents: [shiftedjacobibilin-conformalfield-linktestfield, integral-currentpairing-self, axis-bounds]
- children: [sphere-integral-fderiv-homext-apply, sphere-integral-inner-mul-inner]
- sketch: Z_a·b = D(homExt ⟨u,b⟩)a; integrate by parts against ⟨ξ,a⟩; first moment of u.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### integral-inner-conformalfield-clm-comp
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.integral_inner_conformalField_CLM_comp
- prose: For d ≠ 2, ∫Z_a·K(u) = 0 when K∘u is tangent along u (main.tex l.396: "since d > 2"; only d = 2 is excluded).
- status: pending · parents: [shiftedjacobibilin-conformalfield-linktestfield]
- children: [conformalfield-islinkvariation, contdiffon-homext-clm-comp, jacobiform-zero-clm-bilin-vanish, shiftedjacobibilin-conformalfield]
- sketch: At h = 0 the form vanishes on K∘u (jacobiform-zero-clm-bilin-vanish) and equals (2 − d)∫Z_a·K(u).
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### shiftedjacobibilin-conformalfield-linktestfield
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.shiftedJacobiBilin_conformalField_linkTestField
- prose: eq:conformal, second identity, any shift h, d ≠ 2: H_h(Z_a,W_b) = (h − d + 2)d/(d+1)⟨Aa,b⟩.
- status: pending · parents: [sq-integral-normsq-firstharmonic-le-pairing-d4, jacobi-gram-le-d5]
- children: [conformalfield-islinkvariation, continuous-sphere-restrict, integrable-sphere-of-continuous, integral-inner-conformalfield, integral-inner-conformalfield-clm-comp, linktestfield-islinkvariation, shiftedjacobibilin-conformalfield]
- sketch: First identity with V = W_b; W_b = Pb − K_b u; the normal part of Pb and K_b u are orthogonal to Z_a; then ∫Z_a·b.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### integral-normsq-conformalfield
- decl: HarmonicMap/Link/Stress.lean:HarmonicMap.integral_normSq_conformalField
- prose: ∫|Z_a|² = −½∫⟨ξ,a⟩∂_a|∇U|²: the harmonic equation tested against the tangent degree-0 field ⟨x,a⟩Z_a.
- status: pending · parents: [conformalfield-stress]
- children: [conformalfield-islinkvariation, conformalfield-smul, contdiffon-conformalfield, contdiffon-gradnormsq, contdiffon-homext-of-contdiffon, continuous-sphere-restrict, gradinner-inner-smul-conformalfield, homext-eqon-of-homogeneous, integrable-sphere-of-continuous, sphere-green-identity]
- sketch: Green with f = u, g = ⟨x,a⟩Z_a; the right side is 0 (Δu ∥ u, g ⟂ u); the left integrand is gradinner-inner-smul-conformalfield.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### integral-inner-mul-fderiv-gradnormsq
- decl: HarmonicMap/Link/Stress.lean:HarmonicMap.integral_inner_mul_fderiv_gradNormSq
- prose: ∫⟨ξ,a⟩∂_a|∇U|² = (d−1)∫|∇u|²⟨ξ,a⟩² − |a|²∫|∇u|² (no harmonicity).
- status: pending · parents: [conformalfield-stress]
- children: [contdiffon-gradnormsq, contdiffon-homext-of-contdiffon, fderiv-homext-inner-mul-gradnormsq, integrable-sphere-of-continuous, sphere-integral-fderiv-homext-apply]
- sketch: sphere-integral-fderiv-homext-apply for g = ⟨x,a⟩|∇U|² and the pointwise formula fderiv-homext-inner-mul-gradnormsq.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### conformalfield-stress
- decl: HarmonicMap/Link/Stress.lean:HarmonicMap.conformalField_stress
- prose: eq:stress, first identity, arbitrary direction a, all d.
- status: pending · parents: [conformalfield-stress-sum, fivespheredata-of-frames, axis-bounds, sum-weight-conformalmass-le]
- children: [integral-inner-mul-fderiv-gradnormsq, integral-normsq-conformalfield]
- sketch: Combine the two previous integral identities (ring).
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### integral-gradnormsq-mul-inner-mul-inner
- decl: HarmonicMap/Link/Stress.lean:HarmonicMap.integral_gradNormSq_mul_inner_mul_inner
- prose: eq:stress, second identity: ∫|∇u|²⟨u,b⟩⟨ξ,a⟩ = d/(d+1)⟨Aa,b⟩.
- status: pending · parents: [integral-gradnormsq-mul-inner-firstharmonic, energy-gram-le, integral-inner-clm, axis-bounds]
- children: [contdiffon-homext-clm-comp, contdiffon-homext-of-contdiffon, gradinner-comm, laplacian-homext-clm-comp-link, laplacian-homext-linear, sphere-green-identity, sphere-integral-inner-mul-inner]
- sketch: Green twice for ⟨b,u⟩ and ⟨a,ξ⟩: −Δ gives |∇u|²⟨b,u⟩ on one side and d⟨a,ξ⟩ on the other; first moment of u.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### conformalfield-stress-sum
- decl: HarmonicMap/Link/Stress.lean:HarmonicMap.conformalField_stress_sum
- prose: First stress identity summed over the directions Aᵗb_α for a linear A (replaces the singular bases of main.tex l.417–421).
- status: pending · parents: [energy-le-four-c-d4]
- children: [conformalfield-stress, contdiffon-gradnormsq, integrable-sphere-of-continuous]
- sketch: Sum conformalfield-stress; |Aξ|² = Σ⟨ξ,Aᵗb_α⟩².
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### integral-gradnormsq-mul-inner-firstharmonic
- decl: HarmonicMap/Link/Stress.lean:HarmonicMap.integral_gradNormSq_mul_inner_firstHarmonic
- prose: ∫|∇u|²u·v = d∫|v|², v = firstHarmonic u.
- status: pending · parents: [sq-integral-normsq-firstharmonic-le]
- children: [contdiffon-gradnormsq, continuous-sphere-restrict, integrable-sphere-of-continuous, integral-gradnormsq-mul-inner-mul-inner, sum-normsq-adjoint-eq-sphere-integral]
- sketch: Expand u·v in the basis b_α; second stress identity with a = Aᵗb_α; Σ|Aᵗb_α|² = (d+1)∫|v|².
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### sq-integral-normsq-firstharmonic-le
- decl: HarmonicMap/Link/Stress.lean:HarmonicMap.sq_integral_normSq_firstHarmonic_le
- prose: (d∫|v|²)² ≤ (∫|∇u|²)(∫|∇u|²|v|²) (main.tex l.422–424).
- status: pending · parents: [energy-le-four-c-d4]
- children: [contdiffon-gradnormsq, continuous-sphere-restrict, integrable-sphere-of-continuous, integral-gradnormsq-mul-inner-firstharmonic, sphere-sq-integral-mul-le]
- sketch: Previous identity, weighted Cauchy–Schwarz, (u·v)² ≤ |v|² since |u| = 1.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### sphere-integral-fderiv-homext-apply
- decl: HarmonicMap/Sphere/FirstMoment.lean:HarmonicMap.sphere_integral_fderiv_homExt_apply
- prose: ∫D(homExt g)(ξ)a = d∫⟨ξ,a⟩g for smooth scalar g on S^d, all d.
- status: pending · parents: [integral-inner-conformalfield, integral-inner-mul-fderiv-gradnormsq, integral-mul-angularderiv, two-mul-integral-inner-mul-trace]
- children: [contdiffon-homext-of-contdiffon, gradinner-comm, gradinner-homext-inner-right, laplacian-homext-linear, sphere-green-identity]
- sketch: D(homExt g)a = ⟨∇g,∇⟨ξ,a⟩⟩ on S^d; Green; −Δ⟨ξ,a⟩ = d⟨ξ,a⟩.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### sphere-integral-inner-mul-inner
- decl: HarmonicMap/Sphere/FirstMoment.lean:HarmonicMap.sphere_integral_inner_mul_inner
- prose: ∫⟨ξ,a⟩⟨u,b⟩ = ⟨Aa,b⟩/(d+1), A = firstHarmonic u.
- status: pending · parents: [integral-inner-conformalfield, integral-gradnormsq-mul-inner-mul-inner, coeff-harmonicproj-one, integral-inner-clm, axis-bounds, harmoniccomponentsq-inner]
- children: [continuous-sphere-restrict, firstharmonic-apply, integrable-sphere-of-continuous]
- sketch: firstharmonic-apply paired with b.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### sum-normsq-adjoint-eq-sphere-integral
- decl: HarmonicMap/Sphere/FirstMoment.lean:HarmonicMap.sum_normSq_adjoint_eq_sphere_integral
- prose: Σ_α|Aᵗb_α|² = (d+1)∫|Aξ|² for a linear A and an orthonormal target basis.
- status: pending · parents: [integral-gradnormsq-mul-inner-firstharmonic, sq-integral-normsq-firstharmonic-le-pairing-d4, energy-le-four-c-d4, fivespheredata-of-frames, moment-master-identity, integral-normsq-clm, sum-height-eq]
- children: [integrable-sphere-of-continuous, sphere-inner-moment]
- sketch: |Aξ|² = Σ⟨ξ,Aᵗb_α⟩²; second moments of the sphere.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### sphere-sq-integral-mul-le
- decl: HarmonicMap/Sphere/FirstMoment.lean:HarmonicMap.sphere_sq_integral_mul_le
- prose: Weighted Cauchy–Schwarz on S^d for continuous w ≥ 0 and f.
- status: pending · parents: [sq-integral-normsq-firstharmonic-le]
- children: [integrable-sphere-of-continuous]
- sketch: ∫w(f+t)² ≥ 0 for all t; discriminant.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### conformalfield-smul
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.conformalField_smul
- prose: LEAF. Z_a(rx) = r⁻¹Z_a(x) for r > 0 (derivative of a degree-0 map).
- status: proven · parents: [homext-conformalfield, integral-normsq-conformalfield]
- audit: ac YES (2026-12-16 r1)

### homext-conformalfield
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.homExt_conformalField
- prose: homExt Z_a = |x|Z_a off 0.
- status: pending · parents: [laplacian-homext-conformalfield, fderiv-homext-conformalfield', homext-conformalfield-sphere, laplacian-homext-conformalfield-eq]
- children: [conformalfield-smul]
- sketch: conformalfield-smul with r = |x|⁻¹.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### contdiffon-conformalfield
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.contDiffOn_conformalField
- prose: LEAF. Z_a is C^∞ off 0.
- status: proven · parents: [conformalfield-islinkvariation, laplacian-homext-conformalfield, integral-normsq-conformalfield, exists-hessian-frame, continuouson-gramnormsq, contdiffon-homext-conformalfield, continuouson-hessiangram, sum-integral-gradinner-conformalfield, fderiv-homext-conformalfield', gradinner-link-comp-gradient, gradinner-smul-conformalfield, integral-gram-hessian-eq, integral-sum-sq-tangentialhessian, laplacian-homext-conformalfield-eq, sq-integral-energy-laplacian-le]
- audit: ac YES (2026-12-16 r1)

### fderiv-conformalfield-apply-self
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.fderiv_conformalField_apply_self
- prose: LEAF. Euler: DZ_a(x)x = −Z_a(x) off 0.
- status: proven · parents: [laplacian-homext-conformalfield, hessian-apply-self, laplacian-homext-conformalfield-eq]
- audit: ac YES (2026-12-16 r1)

### gradinner-homext-inner-right
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.gradInner_homExt_inner_right
- prose: LEAF. ⟨∇g,∇⟨ξ,a⟩⟩ = D(homExt g)(ξ)a on S^d for a scalar g.
- status: proven · parents: [sphere-integral-fderiv-homext-apply]
- audit: ac YES (2026-12-16 r1)

### gradinner-inner-smul-conformalfield
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.gradInner_inner_smul_conformalField
- prose: LEAF. ⟨∇U,∇(⟨x,a⟩Z_a)⟩ = |Z_a|² + ½⟨x,a⟩∂_a|∇U|² off 0 (product rule, symmetric second derivative).
- status: proven · parents: [integral-normsq-conformalfield]
- audit: ac YES (2026-12-16 r1)

### fderiv-homext-inner-mul-gradnormsq
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.fderiv_homExt_inner_mul_gradNormSq
- prose: LEAF. D(homExt(⟨x,a⟩|∇U|²))(ξ)a = |a|²|∇U|² + ⟨ξ,a⟩∂_a|∇U|² + |∇U|²⟨ξ,a⟩² on S^d.
- status: proven · parents: [integral-inner-mul-fderiv-gradnormsq]
- audit: ac YES (2026-12-16 r1)

### laplacian-fun-smul
- decl: HarmonicMap/Calculus/Laplacian.lean:HarmonicMap.laplacian_fun_smul
- prose: LEAF. Δ(φG) = φΔG + 2DG(∇φ) + (Δφ)G for C² φ, G.
- status: proven · parents: [laplacian-homext-conformalfield, laplacian-homext-conformalfield-eq]
- audit: ac YES (2026-12-16 r1)

### laplacian-norm
- decl: HarmonicMap/Calculus/Laplacian.lean:HarmonicMap.laplacian_norm
- prose: LEAF. Δ|x| = (dim E − 1)/|x| off 0.
- status: proven · parents: [laplacian-homext-conformalfield, laplacian-homext-conformalfield-eq]
- audit: ac YES (2026-12-16 r1)

### laplacian-fderiv-apply
- decl: HarmonicMap/Calculus/Laplacian.lean:HarmonicMap.laplacian_fderiv_apply
- prose: LEAF. Δ(∂_a f) = ∂_a(Δf) for C³ f.
- status: proven · parents: [laplacian-homext-conformalfield, laplacian-homext-conformalfield-eq]
- audit: ac YES (2026-12-16 r1)

### contdiffon-gradnormsq
- decl: HarmonicMap/Calculus/Laplacian.lean:HarmonicMap.contDiffOn_gradNormSq
- prose: LEAF. |∇f|² is C^∞ on an open set where f is.
- status: proven · parents: [laplacian-homext-conformalfield, shiftedjacobibilin-conformalfield, integral-normsq-conformalfield, integral-inner-mul-fderiv-gradnormsq, conformalfield-stress-sum, integral-gradnormsq-mul-inner-firstharmonic, sq-integral-normsq-firstharmonic-le, energy-gram-le, continuouson-gradnormsq, integrable-tensordensity, strainweight-spec, contdiffon-homext-gradnormsq, integral-gram-hessian-eq]
- audit: ac YES (2026-12-16 r1)

### isharmonicmapon-homext-compl-zero
- decl: HarmonicMap/Calculus/Harmonic.lean:HarmonicMap.isHarmonicMapOn_homExt_compl_zero
- prose: LEAF. The harmonic equation on S^d holds off 0 for a degree-0 extension.
- status: proven · parents: [laplacian-homext-conformalfield]
- audit: ac YES (2026-12-16 r1)


---

# Headline 3 — smooth `th:main`, n = 6

**Goal (verbatim):** Prove `main_n6` in HarmonicMap/Statement.lean (frozen) via `link_of_homogeneous` and `link_classification_d5` (main.tex
pr:five, chapters I.3–I.5: diagonal frames, eq:single, lem:gram, the regime near equality, eq:reserve, lem:moment, eq:etaaxis, the finite
box check with kernel-checked arithmetic, no native_decide). Reuse the existing d-general infrastructure and the inventory in STATEMENT_PLAN.md.

**Headline:** `decl: HarmonicMap/Statement.lean:HarmonicMap.main_n6` (frozen; so is `HarmonicMap/Statement.lean:HarmonicMap.link_classification_d5`,
both approved 2026-12-17). **Started:** 2026-12-17, branch `n5-statements`, same pin, conventions as pinned above.

**Phase 2 complete:** 2026-12-17. All 24 leaves proven (run `wf_e66bb828-c97`, 23 by fill agents with independent verifiers, `moment_of_raw` by the
orchestrator; see FILL.md). No `sorry` in `HarmonicMap/`; `#print axioms` of `main_n6` and of every node: `[propext, Classical.choice, Quot.sound]`
(`FiveBox.clear_root`: `[propext]`).

**Phase 1 complete:** 2026-12-17. 168 new nodes, of which 24 are leaves (the 24 `sorry`s on disk); everything else is proved from them. The node
list, children and parents are generated from the compiled proofs (`.blueprint/edges.lean`, `.blueprint/mkTree.awk`), the prose from the docstrings.
Nodes of the first two trees are reused as children. The 109 kernel pieces `clear_part1 … clear_part109` are not listed (they are children of `fivebox-clear-root`).

New definitions (in `HarmonicMap/Defs/`): `FiveSphereData` (the finite list of real inequalities, I.3–I.4), `gramCoeff` (A_τ(N), τ = z²/2),
`FiveBox` … `FiveBox.clear` (the box test in ℕ arithmetic), `linkResidual` (w), `residualMass` (c ρ_i), `residualExcess` (c f_i), `quadraticMoment`,
`cubicMoment`, `sphereMul` (multiplication by ⟨ξ,e⟩ on L²), `HarmonicLadder` (the structure used in place of the basis Y_l).

Decisions (all internal; no statement of the paper is changed):
* The geometry delivers `FiveSphereData`; the rest of pr:five is about real numbers. `a_i > 0` is not used, only `a_i ≥ 0`.
* `ω = (|ū|² − ∫⟨ū,u⟩²)/c = (1−ν)η` replaces ν, so nothing is divided by |ū|².
* lem:moment is proved from two facts on multiplication by x = ⟨ξ,e⟩: degree l goes to degrees l ± 1, and
  (2l+d+1)‖up φ‖² = ‖φ‖² + (2l+d−3)‖down φ‖². No basis Y_l, no parity splitting; the constants 23/200, 89/50, 1/10, 18, 252/5, 59 are the paper's.
* The fourth moments of a unit vector follow from the same two facts.
* Box test: ℕ arithmetic with unit 1/(240·2²⁴); quantities affine in r evaluated at both ends; N₀H₀ bounded at the left end; the last test uses
  the actual K (`le_of_moment_bound`) instead of K ≥ 8; four passes; split weights 5, 5, 3. 3446 boxes, depth 25 (the paper: 10519 boxes, depth 28).
  Kernel time about 6 CPU minutes; peak memory 1.4 GB per file.

Provenance: Stage B run `wf_0b1faa3a-14c`, 3 independent decompositions of pr:five and 3 of lem:moment; all agree on frames, real-data interface,
near-equality case and box exclusion, and on every constant; the ladder route is the orchestrator's. Audit run `wf_8ce4f6d7-bb2` (10 tasks, 118
verdicts, all PASS) and one separate field-by-field comparison of `FiveSphereData` with the paper (19 of 19 fields agree; the first task for that
scope was stopped by a content filter and returned nothing). "ac n/a (proved helper)": lemma added after the audit, with a complete proof.

### main-n6
- decl: HarmonicMap/Statement.lean:HarmonicMap.main_n6
- prose: Smooth `th:main`, `n = 6`, `k = 5`. A nonconstant smooth stable harmonic map `U : ℝ⁶ \ {0} → S⁵`, homogeneous of degree zero, is `x ↦ A (x / |x|)` for an orthogonal `A`.
- status: pending · parents: []
- children: [link-classification-d5, link-of-homogeneous]
- sketch: link_of_homogeneous 5 5 gives IsStableLink 5 5 U; rescale by ‖x‖⁻¹ between ℝ⁶\{0} and S⁵; apply link_classification_d5.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### link-classification-d5
- decl: HarmonicMap/Statement.lean:HarmonicMap.link_classification_d5
- prose: `pr:five`. A nonconstant smooth link `u : S⁵ → S⁵` satisfying `eq:link` is the restriction of an orthogonal map. For `d = 5` the shift is `h = 4`, so `H(W) ≥ 0` says that the first Jacobi eigenvalue of `u` is at least `-4`, as in the paper.
- status: pending · parents: [main-n6]
- children: [defect-pos, energy-le-five-c-d5, eq-affine-of-energy-le, orthogonal-of-affine, sphere-integral-normsq-one]
- sketch: c > 0 (defect_pos), E ≤ 5c (energy_le_five_c_d5), ∫|u|² = 1; equality in eq:defect gives u = ū + Aξ; orthogonal_of_affine gives A.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### energy-le-five-c-d5
- decl: HarmonicMap/Link/FiveSphere.lean:HarmonicMap.energy_le_five_c_d5
- prose: The energy bound of `pr:five`: `E ≤ 5 (1 - |ū|²)` for a stable link `S⁵ → S⁵` with `|ū| < 1` (`main.tex` lines 828–830).
- status: pending · parents: [link-classification-d5]
- children: [fivespheredata-r-nonpos, exists-singular-frames, fivespheredata-of-frames]
- sketch: Singular frames of A = firstHarmonic u (exists_singular_frames); fiveSphereData_of_frames; r = E/c − 5 ≤ 0 (FiveSphereData.r_nonpos).
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-r-nonpos
- decl: HarmonicMap/FiveSphere/Exclusion.lean:HarmonicMap.FiveSphereData.r_nonpos
- prose: The exclusion for `pr:five`: the inequalities of `FiveSphereData` force `r = 0`, that is `E ≤ 5 c`.
- status: pending · parents: [energy-le-five-c-d5]
- children: [fivebox-clear-root, fivespheredata-clear-eq-false, fivespheredata-mem-root, fivespheredata-r-nonpos-of-le]
- sketch: r ≤ 1/80: r_nonpos_of_le. r ≥ 1/80: the root box contains the parameters, so clear_eq_false contradicts clear_root.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### exists-singular-frames
- decl: HarmonicMap/LinearAlgebra/SingularFrames.lean:HarmonicMap.exists_singular_frames
- prose: LEAF (proved 2026-12-17). Singular value decomposition with ordered entries: `A e_i = s_i b_i` and `Aᵗ b_i = s_i e_i` for orthonormal bases `e`, `b` and `0 ≤ s_0 ≤ s_1 ≤ ⋯`.
- status: proven · parents: [energy-le-five-c-d5]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-of-frames
- decl: HarmonicMap/Link/FiveSphere.lean:HarmonicMap.fiveSphereData_of_frames
- prose: The geometric half of `pr:five` (`main.tex` lines 447–519, 553–661 and 740–746): the normalized energies of a stable link in singular frames satisfy all the inequalities of `FiveSphereData`.
- status: pending · parents: [energy-le-five-c-d5]
- children: [conformalfield-stress, cubicmoment-self-sq-le, cubicmoment-sq-le-of-orthogonal, energy-gram-le, integral-gradnormsq-mul-inner-sq, integral-inner-sub-average-sq, jacobi-gram-le-d5, linktestfield-islinkvariation, moment-of-raw, perp-mass-ge, raw-moment-le, residualexcess-nonneg, residualmass-nonneg, shiftedjacobiform-linktestfield-le, eq-all-sum-identity, sphere-integral-normsq-one, sphere-pythagoras, sum-integral-normsq-conformalfield, sum-normsq-adjoint-eq-sphere-integral, sum-normsq-quadraticmoment-le, sum-residualexcess, sum-residualmass]
- sketch: Each field is one of the general identities divided by c: totals (conformal fields, eq:all), the two Gram inequalities, eq:single with the height energy, perp_mass_ge for ω, sum_normSq_quadraticMoment_le for y, raw_moment_le and moment_of_raw for eq:momentfive.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivebox-clear-root
- decl: HarmonicMap/FiveSphere/BoxCheck.lean:HarmonicMap.FiveBox.clear_root
- prose: The finite evaluation of `main.tex` lines 799–822: the subdivision rejects every box.
- status: pending · parents: [fivespheredata-r-nonpos]
- children: [clear-of-halves]
- sketch: 109 subtrees of the subdivision, each evaluated by the kernel (decide +kernel, ℕ arithmetic), joined by clear_of_halves. 3446 boxes, depth 25.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-clear-eq-false
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.clear_eq_false
- prose: Soundness of the subdivision (`main.tex` lines 823–828).
- status: pending · parents: [fivespheredata-r-nonpos]
- children: [fivebox-mem-halves, fivespheredata-reject-eq-false, boxunit-pos]
- sketch: Induction on the depth: a box with a point is not rejected (reject_eq_false) and one half contains the point (FiveBox.Mem.halves).
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-mem-root
- decl: HarmonicMap/FiveSphere/Exclusion.lean:HarmonicMap.FiveSphereData.mem_root
- prose: The root box contains all parameters with `1 / 80 ≤ r` (`main.tex` line 807).
- status: pending · parents: [fivespheredata-r-nonpos]
- children: [fivespheredata-rho-nonneg, fivespheredata-seven-rho-le, fivespheredata-three-r-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-r-nonpos-of-le
- decl: HarmonicMap/FiveSphere/NearEquality.lean:HarmonicMap.FiveSphereData.r_nonpos_of_le
- prose: The regime near equality (`main.tex` lines 521–538): `r ≤ 1 / 80` forces `r = 0`.
- status: pending · parents: [fivespheredata-r-nonpos]
- children: [fivespheredata-omega-nonneg, fivespheredata-r-nonneg, fivespheredata-seven-rho-le, fivespheredata-sigma-five-le, fivespheredata-sigma-zero-ge, fivespheredata-sq-sum-sqrt-le, sqrt-ge-quadratic]
- sketch: τ = 2: σ_1 ≥ 1 − 15r/2, σ_6 ≤ 1 + 11r/2, √(1+y) ≥ 1 + y/2 − y²/6, against (6/5)√((5+r)(5−3r)).
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### cubicmoment-self-sq-le
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.cubicMoment_self_sq_le
- prose: The cubic coupling in the direction `e` itself (`main.tex` lines 639–647): `9 · 128 (∫ x³ (b · w))² ≤ excess`.
- status: pending · parents: [fivespheredata-of-frames]
- children: [contdiffon-homext-inner-linkresidual, cubiccomponent-le, inner-linkresidual-moments, sphere-cubic-moment-sq-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### cubicmoment-sq-le-of-orthogonal
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.cubicMoment_sq_le_of_orthogonal
- prose: The cubic coupling in a direction `a ⊥ e` (`main.tex` lines 637–648): `9 · (1920 / 7) (∫ x² ⟨ξ, a⟩ (b · w))² ≤ excess` and, with `59 = 32 + 3 · 9`, `59 · (1920 / 7) (∫ x² ⟨ξ, a⟩ (b · w))² ≤ 32 mass + 3 excess`.
- status: pending · parents: [fivespheredata-of-frames]
- children: [contdiffon-homext-inner-linkresidual, cubiccomponent-le, inner-linkresidual-moments, sphere-cubic-moment-sq-le-of-orthogonal]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### energy-gram-le
- decl: HarmonicMap/Link/FiveGram.lean:HarmonicMap.energy_gram_le
- prose: The Gram determinant of `⟨ξ, a⟩, b · u` for the weight `|∇u|²` (`main.tex` lines 496–502).
- status: pending · parents: [fivespheredata-of-frames]
- children: [contdiffon-gradnormsq, continuous-sphere-restrict, integral-gradnormsq-mul-inner-mul-inner, sphere-sq-integral-mul-mul-le]
- sketch: Weighted Cauchy–Schwarz and the second identity of eq:stress.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### integral-gradnormsq-mul-inner-sq
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.integral_gradNormSq_mul_inner_sq
- prose: The height energy `T_i` of `eq:diagfive` (`main.tex` lines 511–513): `∫ |∇u|² (b · u)² = d |Aᵗ b|² / (d + 1) + 2 (d + 1) ∫ (b · w)² + excess`.
- status: pending · parents: [fivespheredata-of-frames, height-nonneg, integral-component-eq, residual-le-total, residual-smul]
- children: [energy-split-firstharmonic, firstharmonic-inner, gradnormsq-congr-simp, integral-inner-clm-sq, rellich-inner-link, sphereaverage-inner]
- sketch: The height equation (rellich_inner_link) and the energy splitting of the scalar function b · u.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### integral-inner-sub-average-sq
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.integral_inner_sub_average_sq
- prose: LEAF (proved 2026-12-17). The component `b · (u - ū)` splits into `b · A ξ` and `b · w`: `∫ (b · (u - ū))² = |Aᵗ b|² / (d + 1) + ∫ (b · w)²`.
- status: proven · parents: [fivespheredata-of-frames, height-nonneg]
- audit: ac YES (2026-12-17 r1)

### jacobi-gram-le-d5
- decl: HarmonicMap/Link/FiveGram.lean:HarmonicMap.jacobi_gram_le_d5
- prose: The Gram determinant of `Z_a, W_b` for `H` on `S⁵`, where `δ = h - d + 2 = 1` (`main.tex` lines 447 and 495–500).
- status: pending · parents: [fivespheredata-of-frames]
- children: [conformalfield-islinkvariation, linktestfield-islinkvariation, shiftedjacobibilin-conformalfield, shiftedjacobibilin-conformalfield-linktestfield, shiftedjacobibilin-self, sq-sum-shiftedjacobibilin-le]
- sketch: Cauchy–Schwarz for H and both forms of eq:conformal, δ = 1.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### moment-of-raw
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.moment_of_raw
- prose: LEAF (proved 2026-12-17). The normalization in `eq:momentfive` (`main.tex` lines 636–660): real numbers only. The Cauchy–Schwarz inequality for the last five components and `2304 / 128 = 18`, `2304 · 7 / 1920 · 6 = 252 / 5` turn `raw_moment_le`, divided by `c`, into `eq:momentfive`.
- status: proven · parents: [fivespheredata-of-frames]
- audit: ac YES (2026-12-17 r1)

### perp-mass-ge
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.perp_mass_ge
- prose: LEAF (proved 2026-12-17). The mass in the hyperplane `⊥ m` (`main.tex` lines 743–746): the degree-one part of the projection of the link to `m^⊥` has at most the mass of the projection, `|m|² ∫ |A ξ|² - |Aᵗ m|² / (d + 1) ≤ |m|² - ∫ ⟨m, u⟩²`.
- status: proven · parents: [fivespheredata-of-frames]
- audit: ac YES (2026-12-17 r1)

### raw-moment-le
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.raw_moment_le
- prose: `lem:moment` before division by `c` (`main.tex` lines 602–660): in singular frames `Aᵗ b_i = s_i e_i`, with `Q = ∑ |∫ x (b_i · w) ξ|²` and `x = ⟨ξ, e_0⟩`.
- status: pending · parents: [fivespheredata-of-frames]
- children: [abs-mean-coupling-le, integral-sq-mul-normsq-linkresidual-le, mixed-coupling-eq, moment-master-identity]
- sketch: Master identity; quadratic moment summed over the target basis; mean coupling; mixed term in frames.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### residualexcess-nonneg
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.residualExcess_nonneg
- prose: `f_i ≥ 0`: the spectral gap for `b · w` (`main.tex` line 468).
- status: pending · parents: [fivespheredata-of-frames, normalized-energy-lt, residual-le-total, second-test-scalar]
- children: [contdiffon-homext-inner-linkresidual, inner-linkresidual-moments, spectral-gap-scalar]
- sketch: The spectral gap λ₂ = 2(d+1) for b · w.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### residualmass-nonneg
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.residualMass_nonneg
- prose: `ρ_i ≥ 0`.
- status: proven · parents: [fivespheredata-of-frames, normalized-energy-lt, residual-le-total, second-test-scalar]
- audit: ac YES (2026-12-17 r1)

### shiftedjacobiform-linktestfield-le
- decl: HarmonicMap/Link/SingleField.lean:HarmonicMap.shiftedJacobiForm_linkTestField_le
- prose: `eq:single` (`main.tex` lines 371–372): for a unit target vector `b` and `h ≥ 0`, `H(W_b) ≤ 3 ∫ |∇u|² (b · u)² - E + h (c - ∫ (b · (u - ū))²)`.
- status: pending · parents: [fivespheredata-of-frames, height-nonneg]
- children: [integral-normsq-linktestfield-le, linktestfield-islinkvariation, shifted-jacobi-hshift, shiftedjacobiform-zero-linktestfield-unit]
- sketch: H = Q + h∫|W|², the identity for Q(W_b) and integral_normSq_linkTestField_le.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sum-integral-normsq-conformalfield
- decl: HarmonicMap/Link/FiveGram.lean:HarmonicMap.sum_integral_normSq_conformalField
- prose: LEAF (proved 2026-12-17). The first identity of `eq:totals` (`main.tex` line 472): `∑ ∫ |Z_{e_i}|² = E` over an orthonormal source basis.
- status: proven · parents: [fivespheredata-of-frames]
- audit: ac YES (2026-12-17 r1)

### sum-normsq-quadraticmoment-le
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.sum_normSq_quadraticMoment_le
- prose: The first claim of `lem:moment` (`36 y ≤ a_1`, `main.tex` lines 565 and 599–600), in every dimension: `(d + 1)³ ∑ |∫ x (b_i · w) ξ|² ≤ ∫ |Z_e|²`.
- status: pending · parents: [fivespheredata-of-frames]
- children: [conformalfield-islinkvariation, continuous-sphere-restrict, integrable-sphere-of-continuous, integral-inner-conformalfield-smul, sphere-bessel-one]
- sketch: ∫⟨b,Z_e⟩ξ = (d+1)∫x(b·w)ξ and Bessel in degree one, summed over b_i.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sum-residualexcess
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.sum_residualExcess
- prose: LEAF (proved 2026-12-17). `∑ f_i = f` (`main.tex` lines 453 and 459): the excess of `w` over an orthonormal target basis is `E - d s - 2 (d + 1) ∫ |w|²`, where `s = ∫ |A ξ|²`.
- status: proven · parents: [fivespheredata-of-frames, residual-le-total, sum-height-eq]
- audit: ac YES (2026-12-17 r1)

### sum-residualmass
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.sum_residualMass
- prose: LEAF (proved 2026-12-17). `∑ ρ_i = ρ`: the mass of `w` over an orthonormal target basis.
- status: proven · parents: [fivespheredata-of-frames, integral-sq-mul-normsq-linkresidual-le, residual-le-total, sum-height-eq]
- audit: ac YES (2026-12-17 r1)

### clear-of-halves
- decl: HarmonicMap/FiveSphere/BoxCheck/Basic.lean:HarmonicMap.clear_of_halves
- prose: If both halves are cleared, so is the box.
- status: proven · parents: [fivebox-clear-root]
- audit: ac YES (2026-12-17 r1)

### fivebox-mem-halves
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveBox.Mem.halves
- prose: The two halves of a box cover it (`main.tex` lines 811–813 and 827).
- status: proven · parents: [fivespheredata-clear-eq-false]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-reject-eq-false
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.reject_eq_false
- prose: A box that contains the parameters of some data is not rejected.
- status: pending · parents: [fivespheredata-clear-eq-false]
- children: [fivespheredata-pass-sound]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### boxunit-pos
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.boxUnit_pos
- prose: Helper lemma, see the declaration.
- status: proven · parents: [fivespheredata-clear-eq-false, fivespheredata-pass-sound, fivespheredata-eta-axis-box, fivespheredata-last-test-box, fivespheredata-massall-le, fivespheredata-massrest-le, fivespheredata-moment-box, fivespheredata-range-box, fivespheredata-reserve-le-box, fivespheredata-sums-below, fivespheredata-toolarge-eq-false, massof-le, rootlo-sub-le, fivespheredata-le-loss, fivespheredata-rholo-le, fivespheredata-rho-le-rhohi, fivespheredata-restrow-le, fivespheredata-totalrow-le, fivespheredata-le-fhi, sqrt-le-roothi, fiverow-bound-le, boxcoeff-aux]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-rho-nonneg
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.rho_nonneg
- prose: Helper lemma, see the declaration.
- status: proven · parents: [fivespheredata-mem-root, fivespheredata-r-nonneg, fivespheredata-sigma-five-le, fivespheredata-rholo-le, fivespheredata-rho-le-rhohi, fivespheredata-restrow-le, fivespheredata-totalrow-le]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-seven-rho-le
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.seven_rho_le
- prose: Helper lemma, see the declaration.
- status: proven · parents: [fivespheredata-mem-root, fivespheredata-r-nonpos-of-le, fivespheredata-r-nonneg, fivespheredata-expense-two-le, fivespheredata-le-loss, fivespheredata-sum-rest-pos]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-three-r-le
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.three_r_le
- prose: Helper lemma, see the declaration.
- status: pending · parents: [fivespheredata-mem-root, fivespheredata-range-box, fivespheredata-sum-rest-pos]
- children: [fivespheredata-omega-nonneg]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-omega-nonneg
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.omega_nonneg
- prose: Helper lemma, see the declaration.
- status: proven · parents: [fivespheredata-r-nonpos-of-le, fivespheredata-three-r-le, fivespheredata-one-add-eta-mul-mass-le, fivespheredata-eta-axis, fivespheredata-t-zero-lt]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-r-nonneg
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.r_nonneg
- prose: Helper lemma, see the declaration.
- status: pending · parents: [fivespheredata-r-nonpos-of-le, fivespheredata-sigma-five-le, fivespheredata-sigma-zero-ge, fivespheredata-gramcoeff-mul-sigma-ge, fivespheredata-one-add-eta-mul-mass-le, fivespheredata-rholo-le, fivespheredata-le-fhi]
- children: [fivespheredata-rho-nonneg, fivespheredata-seven-rho-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-sigma-five-le
- decl: HarmonicMap/FiveSphere/NearEquality.lean:HarmonicMap.FiveSphereData.sigma_five_le
- prose: The largest singular value near equality: `σ_6 ≤ 1 + 11 r / 2` (`main.tex` line 528).
- status: pending · parents: [fivespheredata-r-nonpos-of-le]
- children: [fivespheredata-expense-two-le, fivespheredata-gramcoeff-mul-sum-ge, fivespheredata-gramcoeff-two-le, fivespheredata-r-nonneg, fivespheredata-rho-nonneg]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-sigma-zero-ge
- decl: HarmonicMap/FiveSphere/NearEquality.lean:HarmonicMap.FiveSphereData.sigma_zero_ge
- prose: The smallest singular value near equality: `σ_1 ≥ 1 - 15 r / 2` (`main.tex` line 527).
- status: pending · parents: [fivespheredata-r-nonpos-of-le]
- children: [fivespheredata-expense-two-le, fivespheredata-gramcoeff-mul-sigma-ge, fivespheredata-gramcoeff-two-le, fivespheredata-r-nonneg]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-sq-sum-sqrt-le
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.sq_sum_sqrt_le
- prose: `eq:rootfive` (`main.tex` lines 483–485): the sum of the first Gram matrices over `J`.
- status: proven · parents: [fivespheredata-r-nonpos-of-le, fivespheredata-one-add-eta-mul-mass-le, fivespheredata-sum-rest]
- audit: ac YES (2026-12-17 r1)

### sqrt-ge-quadratic
- decl: HarmonicMap/FiveSphere/NearEquality.lean:HarmonicMap.sqrt_ge_quadratic
- prose: `√(1 + y) ≥ 1 + y / 2 - y² / 6` for `|y| ≤ 15 / 160` (`main.tex` line 530).
- status: proven · parents: [fivespheredata-r-nonpos-of-le]
- audit: ac YES (2026-12-17 r1)

### contdiffon-homext-inner-linkresidual
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.contDiffOn_homExt_inner_linkResidual
- prose: LEAF (proved 2026-12-17). The components of `w` are smooth.
- status: proven · parents: [cubicmoment-self-sq-le, cubicmoment-sq-le-of-orthogonal, residualexcess-nonneg, integral-sq-mul-normsq-linkresidual-le]
- audit: ac YES (2026-12-17 r1)

### cubiccomponent-le
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.cubicComponent_le
- prose: LEAF (proved 2026-12-17). The cubic harmonics cost `λ₃ - λ₂ = 9` and have mass at most `∫ g²` (`main.tex` lines 629 and 647–648).
- status: proven · parents: [cubicmoment-self-sq-le, cubicmoment-sq-le-of-orthogonal]
- audit: ac YES (2026-12-17 r1)

### inner-linkresidual-moments
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.inner_linkResidual_moments
- prose: LEAF (proved 2026-12-17). The components of `w` have no harmonics of degree zero and one.
- status: proven · parents: [cubicmoment-self-sq-le, cubicmoment-sq-le-of-orthogonal, residualexcess-nonneg, integral-sq-mul-normsq-linkresidual-le]
- audit: ac YES (2026-12-17 r1)

### sphere-cubic-moment-sq-le
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.sphere_cubic_moment_sq_le
- prose: The cubic coupling (`main.tex` lines 636–647): `(∫ x² ⟨ξ, a⟩ g)² ≤ |a|² ‖Π₃ g‖² / 128`, where `1 / 128 = (3 / 64) / 6`.
- status: pending · parents: [cubicmoment-self-sq-le]
- children: [harmonicladder-cubic-le, cubic-aux-moment, exists-linear-mem, inner-tolp-eq-zero-of-one, memlp-sphere-of-continuouson, norm-sq-proj-tolp, sphere-harmonicladder]
- sketch: HarmonicLadder.cubic_le for v = ⟨ξ,a⟩, ‖v‖² = |a|²/6.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sphere-cubic-moment-sq-le-of-orthogonal
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.sphere_cubic_moment_sq_le_of_orthogonal
- prose: The cubic coupling for a direction `a ⊥ e`: the constant is `7 / 1920 = (7 / 320) / 6` (`main.tex` lines 637–640).
- status: pending · parents: [cubicmoment-sq-le-of-orthogonal]
- children: [harmonicladder-cubic-le-of-orthogonal, coefn-spheremul, cubic-aux-moment, evalpoly-homogeneous-zero-const, exists-harmonicpoly-of-mem, exists-linear-mem, inner-eq-integral-of-aeeq, inner-tolp-eq-zero-of-one, memlp-sphere-of-continuouson, norm-sq-proj-tolp, sphere-harmonicladder, sphere-inner-moment]
- sketch: As above with cubic_le_of_orthogonal: x v has mean ⟨a,e⟩/6 = 0.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sphere-sq-integral-mul-mul-le
- decl: HarmonicMap/Link/FiveGram.lean:HarmonicMap.sphere_sq_integral_mul_mul_le
- prose: LEAF (proved 2026-12-17). Weighted Cauchy–Schwarz on the sphere for two functions.
- status: proven · parents: [energy-gram-le]
- audit: ac YES (2026-12-17 r1)

### firstharmonic-inner
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.firstHarmonic_inner
- prose: The first harmonic of a component.
- status: pending · parents: [integral-gradnormsq-mul-inner-sq, integral-component-eq]
- children: [continuous-sphere-restrict, firstharmonic-apply, integrable-sphere-of-continuous]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### gradnormsq-congr-simp
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.gradNormSq.congr_simp
- prose: Helper lemma, see the declaration.
- status: proven · parents: [integral-gradnormsq-mul-inner-sq]
- audit: ac n/a (proved helper)

### integral-inner-clm-sq
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.integral_inner_CLM_sq
- prose: `∫ ⟨b, L ξ⟩² = |Lᵗ b|² / (d + 1)` for a linear map `L`.
- status: pending · parents: [integral-gradnormsq-mul-inner-sq, integral-component-eq]
- children: [sphere-inner-moment]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### sphereaverage-inner
- decl: HarmonicMap/Link/Residual.lean:HarmonicMap.sphereAverage_inner
- prose: The mean of a component.
- status: pending · parents: [integral-gradnormsq-mul-inner-sq, energy-mean-le, harmoniccomponentsq-inner, integral-component-eq, reducedbilin-average]
- children: [continuous-sphere-restrict, integrable-sphere-of-continuous]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### abs-mean-coupling-le
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.abs_mean_coupling_le
- prose: LEAF (proved 2026-12-17). Only the degree-two part couples with the mean (`main.tex` lines 614–615): `|∫ x² m · w| ≤ |m| (∑ |∫ x (b_i · w) ξ|²)^{1/2}` for a unit vector `e`.
- status: proven · parents: [raw-moment-le]
- audit: ac YES (2026-12-17 r1)

### integral-sq-mul-normsq-linkresidual-le
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.integral_sq_mul_normSq_linkResidual_le
- prose: The quadratic moment of `w` on `S⁵` (`main.tex` lines 616–634), summed over a target basis.
- status: pending · parents: [raw-moment-le]
- children: [contdiffon-homext-inner-linkresidual, continuous-sphere-restrict, inner-linkresidual-moments, integrable-sphere-of-continuous, sphere-quadratic-moment-le, sum-residualmass]
- sketch: sphere_quadratic_moment_le for each component b_i · w, summed.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### mixed-coupling-eq
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.mixed_coupling_eq
- prose: LEAF (proved 2026-12-17). The mixed term in diagonal frames (`main.tex` lines 636–646): if `Aᵗ b_i = s_i a_i`, then `∫ x² v · w = ∑ s_i ∫ x² ⟨ξ, a_i⟩ (b_i · w)`.
- status: proven · parents: [raw-moment-le]
- audit: ac YES (2026-12-17 r1)

### moment-master-identity
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.moment_master_identity
- prose: The expansion of `∫ x² |u|² = 1 / (d + 1)` (`main.tex` lines 650–658), in every dimension: `2 c + (d + 1) ∫ |w|² - 2 |A e|² = (d + 1) (d + 3) ∫ x² (|w|² + 2 ū · w + 2 v · w)`.
- status: pending · parents: [raw-moment-le]
- children: [continuous-sphere-restrict, integrable-sphere-of-continuous, integral-add-six, sphere-inner-moment, sphere-inner-sq-mul-inner-sq, sphere-integral-eq-zero-of-odd, sphere-integral-normsq-one, sphere-pythagoras, sum-normsq-adjoint-eq-sphere-integral]
- sketch: Expand x²|u|² with u = ū + Aξ + w; fourth moments of a unit vector; the term x² ū·Aξ is odd; Pythagoras.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### integral-normsq-linktestfield-le
- decl: HarmonicMap/Link/SingleField.lean:HarmonicMap.integral_normSq_linkTestField_le
- prose: The `L²` norm of the field `W_b` (`main.tex` lines 384–386): `∫ |W_b|² ≤ c - ∫ (b · (u - ū))²` for a unit vector `b`, `c = 1 - |ū|²`.
- status: pending · parents: [shiftedjacobiform-linktestfield-le]
- children: [continuous-sphere-restrict, integrable-sphere-of-continuous, integral-inner-sphereaverage, isprobability-spheremeasure, linktestfield-islinkvariation, normsq-linktestfield-le]
- sketch: Pointwise bound with the rotation K_b u, then ∫u = ū.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### integral-inner-conformalfield-smul
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.integral_inner_conformalField_smul
- prose: LEAF (proved 2026-12-17). The first moments of a conformal derivative (`Π₁ Z_1 = 6 Π₁(x Π₂ p)`, `main.tex` line 599): `∫ ⟨b, Z_e⟩ ξ = (d + 1) ∫ x (b · w) ξ`.
- status: proven · parents: [sum-normsq-quadraticmoment-le]
- audit: ac YES (2026-12-17 r1)

### sphere-bessel-one
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.sphere_bessel_one
- prose: Bessel's inequality in degree one: `(d + 1) |∫ f ξ|² ≤ ∫ f²`.
- status: pending · parents: [sum-normsq-quadraticmoment-le]
- children: [isprobability-spheremeasure, norm-sq-proj-one, norm-sq-tolp-integral]
- sketch: The projection to degree one does not increase the norm.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-pass-sound
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.pass_sound
- prose: Soundness of one pass (`main.tex` lines 703–777). If the parameters of some data lie in the box `X` and `s` is a lower bound for `t₁`, the pass does not reject `X`, and it returns a lower bound for `t₁`.
- status: pending · parents: [fivespheredata-reject-eq-false]
- children: [fivespheredata-eta-axis-box, fivespheredata-last-test-box, fivespheredata-massall-le, fivespheredata-massrest-le, fivespheredata-moment-box, fivespheredata-one-add-eta-mul-mass-le, fivespheredata-range-box, fivespheredata-reserve-le-box, fivespheredata-sums-below, fivespheredata-t-zero-ge, fivespheredata-toolarge-eq-false, fivesums-below-p1, fivesums-below-p5, boxunit-pos, natdiv-le-div]
- sketch: Each alternative of the rejection test is refuted by one bound (range_box, reserve_le_box, tooLarge_eq_false, massAll_le, eta_axis_box, last_test_box); the new lower bound for t₁ is t_zero_ge.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-expense-two-le
- decl: HarmonicMap/FiveSphere/NearEquality.lean:HarmonicMap.FiveSphereData.expense_two_le
- prose: The expense in `eq:subset` at `τ = 2` is at most `56 ρ + 5 f ≤ 8 r` (`main.tex` line 523).
- status: pending · parents: [fivespheredata-sigma-five-le, fivespheredata-sigma-zero-ge]
- children: [fivespheredata-seven-rho-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-gramcoeff-mul-sum-ge
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.gramCoeff_mul_sum_ge
- prose: `eq:subset` (`main.tex` lines 486–488) with `τ = z² / 2`.
- status: pending · parents: [fivespheredata-sigma-five-le, fivespheredata-restrow-le, fivespheredata-totalrow-le]
- children: [fivespheredata-gramcoeff-mul-sigma-ge]
- sketch: Sum over J of the one-index bound: t_i + τT_i ≥ 2(1+z)²β²/N₀ (two_gram_le) combined with eq:diagfive, τ = z²/2.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-gramcoeff-two-le
- decl: HarmonicMap/FiveSphere/NearEquality.lean:HarmonicMap.FiveSphereData.gramCoeff_two_le
- prose: `A_2(5 + r) ≤ 1 + r / 2` (`main.tex` line 524).
- status: proven · parents: [fivespheredata-sigma-five-le, fivespheredata-sigma-zero-ge]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-gramcoeff-mul-sigma-ge
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.gramCoeff_mul_sigma_ge
- prose: The lower bound of `lem:gram` for `t_i + τ T_i`, combined with `eq:diagfive` (`main.tex` lines 505–517), for one index and `τ = z² / 2`.
- status: pending · parents: [fivespheredata-sigma-zero-ge, fivespheredata-gramcoeff-mul-sum-ge]
- children: [fivespheredata-r-nonneg, two-gram-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### harmonicladder-cubic-le
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.cubic_le
- prose: The cubic coupling (`main.tex` lines 636–647): `⟨x² v, g⟩² ≤ (3 / 64) ‖v‖² ‖Π₃ g‖²` for `v` of degree one and `g` orthogonal to degree one.
- status: pending · parents: [sphere-cubic-moment-sq-le]
- children: [harmonicladder-cubic-aux, harmonicladder-up-one-le, harmonicladder-up-two-le]
- sketch: Only the degree-three part of x²v pairs with g: 3/64 = (5/24)(9/40).
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### cubic-aux-moment
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.cubic_aux_moment
- prose: The pairing `⟨x² v, g⟩` for the coordinate function `v = ⟨ξ, a⟩`.
- status: pending · parents: [sphere-cubic-moment-sq-le, sphere-cubic-moment-sq-le-of-orthogonal]
- children: [coefn-spheremul, inner-eq-integral-of-aeeq]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### exists-linear-mem
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.exists_linear_mem
- prose: The coordinate function of `a` as an element of degree one, with its norm.
- status: pending · parents: [sphere-cubic-moment-sq-le, sphere-cubic-moment-sq-le-of-orthogonal, sphere-inner-sq-mul-inner-sq]
- children: [inner-eq-integral-of-aeeq, isprobability-spheremeasure, memlp-top-inner-sphere, sphere-inner-moment, sphericalharmonic-one-eq-linear]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### inner-tolp-eq-zero-of-one
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.inner_toLp_eq_zero_of_one
- prose: A function with vanishing first moments is orthogonal to degree one.
- status: pending · parents: [sphere-cubic-moment-sq-le, sphere-cubic-moment-sq-le-of-orthogonal, exists-class-with-moments]
- children: [evalpoly-homogeneous-one-linear, exists-harmonicpoly-of-mem, inner-eq-integral-of-aeeq]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### norm-sq-proj-tolp
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.norm_sq_proj_toLp
- prose: `harmonicComponentSq` is the squared norm of the projection of the `L²` class.
- status: proven · parents: [sphere-cubic-moment-sq-le, sphere-cubic-moment-sq-le-of-orthogonal, exists-class-with-moments, harmoniccomponentsq-one]
- audit: ac n/a (proved helper)

### sphere-harmonicladder
- decl: HarmonicMap/Sphere/Ladder.lean:HarmonicMap.sphere_harmonicLadder
- prose: Multiplication by `x = ⟨ξ, e⟩` is a ladder for the spherical harmonics of `S^d` (`main.tex` lines 576–599).
- status: pending · parents: [sphere-cubic-moment-sq-le, sphere-cubic-moment-sq-le-of-orthogonal, sphere-quadratic-moment-le, sphere-inner-sq-mul-inner-sq, degreestep-ae-eq-pderiv, inner-spheremul-split, ladder-polar]
- children: [norm-spheremul-le, spheremul-mem-of-succ, spheremul-mem-of-zero, spheremul-symm, sphericalharmonic-orthogonal]
- sketch: Orthogonality of degrees, symmetry, |x| ≤ 1, degree zero and degree l+1.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### harmonicladder-cubic-le-of-orthogonal
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.cubic_le_of_orthogonal
- prose: The cubic coupling, transverse case (`main.tex` lines 637–640): if `x v` has no constant part, the constant improves to `7 / 320`.
- status: pending · parents: [sphere-cubic-moment-sq-le-of-orthogonal]
- children: [harmonicladder-cubic-aux, harmonicladder-identity, harmonicladder-identity-polar, harmonicladder-inner-eq-zero, harmonicladder-sq-le-of-adjoint]
- sketch: No constant part: the downward part of p has norm ≤ ‖v‖/8, hence 7/320.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### coefn-spheremul
- decl: HarmonicMap/Sphere/SphereMul.lean:HarmonicMap.coeFn_sphereMul
- prose: LEAF (proved 2026-12-17). `sphereMul` multiplies by `⟨ξ, e⟩`.
- status: proven · parents: [sphere-cubic-moment-sq-le-of-orthogonal, cubic-aux-moment, sphere-inner-sq-mul-inner-sq, spheremul-mem-of-succ, spheremul-symm, spheremul-tolp, degreestep-ae-eq-pderiv, harmonicproj-inner-degreepart, inner-degreestep-eq-integral, spheremul-add-smul, spheremul-comm, sum-spheremul-spheremul]
- audit: ac YES (2026-12-17 r1)

### exists-harmonicpoly-of-mem
- decl: HarmonicMap/Sphere/HarmonicPoly.lean:HarmonicMap.exists_harmonicPoly_of_mem
- prose: LEAF (proved 2026-12-17). A degree-`j` spherical harmonic is the restriction of one harmonic homogeneous polynomial.
- status: proven · parents: [sphere-cubic-moment-sq-le-of-orthogonal, inner-tolp-eq-zero-of-one, sphere-inner-sq-mul-inner-sq, spheremul-mem-of-succ, inner-tolp-eq-zero-of-zero, degreecurrent-zero, degreestep-zero-ae-eq, harmonicproj-zero-angularderiv, inner-harmonicproj-angularderiv, exists-harmonicproj-zero, harmonic-energy-le-stressmass]
- audit: ac YES (2026-12-17 r1)

### sphere-quadratic-moment-le
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.sphere_quadratic_moment_le
- prose: The quadratic moment (`main.tex` lines 614–634): for `g` without harmonics of degree zero and one, `∫ x² g² ≤ (23/200) ∫ g² + (89/50) · 6 |∫ x g ξ|² + (1/10) (∫ |∇g|² - 12 ∫ g²)`.
- status: pending · parents: [integral-sq-mul-normsq-linkresidual-le]
- children: [harmonicladder-quadratic-le-of-eq, exists-class-with-moments, sphere-harmonicladder, weighted-tail-le]
- sketch: Pass to the L² class of g; HarmonicLadder.quadratic_le for sphere_harmonicLadder with the Parseval tail.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### integral-add-six
- decl: HarmonicMap/Link/LinkMoment.lean:HarmonicMap.integral_add_six
- prose: Additivity of the integral for six summands, in the grouping used below.
- status: proven · parents: [moment-master-identity]
- audit: ac n/a (proved helper)

### sphere-inner-sq-mul-inner-sq
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.sphere_inner_sq_mul_inner_sq
- prose: Fourth moments (`main.tex` lines 650–653) in every dimension: `(d + 1) (d + 3) ∫ ⟨ξ, e⟩² ⟨ξ, a⟩² = |a|² + 2 ⟨a, e⟩²` for `|e| = 1`. For `d = 5` this contains `∫ x⁴ = 1 / 16` and `∫ x² ξ_i² = 1 / 48`.
- status: pending · parents: [moment-master-identity, weighted-quadratic-moments]
- children: [coefn-spheremul, evalpoly-homogeneous-zero-const, exists-harmonicpoly-of-mem, exists-linear-mem, exists-mem-of-harmonicpoly, inner-eq-integral-of-aeeq, isprobability-spheremeasure, sphere-harmonicladder, sphere-inner-moment]
- sketch: ‖x v‖² = ‖p‖² + ‖q‖² for v = ⟨ξ,a⟩, the ladder identity in degree one, and q = ⟨a,e⟩/(d+1).
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sphere-integral-eq-zero-of-odd
- decl: HarmonicMap/Sphere/Moments.lean:HarmonicMap.sphere_integral_eq_zero_of_odd
- prose: The integral of an odd function over `S^d` vanishes.
- status: proven · parents: [moment-master-identity]
- audit: ac YES (2026-12-17 r1)

### normsq-linktestfield-le
- decl: HarmonicMap/Link/SingleField.lean:HarmonicMap.normSq_linkTestField_le
- prose: `|W_b|²` pointwise on the sphere, with `normSq_rotation_le` for the rotation `K_b u`.
- status: pending · parents: [integral-normsq-linktestfield-le]
- children: [normsq-proj-unit, normsq-rotation-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### norm-sq-proj-one
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.norm_sq_proj_one
- prose: LEAF (proved 2026-12-17). `‖Π₁ f‖² = (d + 1) |∫ f ξ|²`: the degree-one projection on `L²(S^d)`.
- status: proven · parents: [sphere-bessel-one, exists-class-with-moments, harmoniccomponentsq-one]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-eta-axis-box
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.eta_axis_box
- prose: `eq:etaaxis` for the numbers of the test: with `L = V boxUnit / D` and `K` as in `FiveBox.pass`, `L ≤ N` and `a_1 + K η ≤ Y = N - L`, in units `1 / boxUnit`.
- status: pending · parents: [fivespheredata-pass-sound]
- children: [fivespheredata-eta-axis, boxunit-pos, natdiv-le-div]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### fivespheredata-last-test-box
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.last_test_box
- prose: The last test never succeeds on a box that contains the parameters of some data.
- status: pending · parents: [fivespheredata-pass-sound]
- children: [boxunit-pos, le-of-moment-bound]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### fivespheredata-massall-le
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.massAll_le
- prose: `𝓑(p) ≤ (25 / 36) (∑ √σ_i)²` (`main.tex` lines 669–687).
- status: pending · parents: [fivespheredata-pass-sound]
- children: [fivesums-below-p1, fivesums-below-p2, fivesums-below-p3, fivesums-below-p4, fivesums-below-p5, fivesums-below-p6, fivesums-below-p-mono, boxunit-pos, massof-le, rootlo-sub-le, sum-sqrt-sub-le-sum-sqrt]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-massrest-le
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.massRest_le
- prose: `𝓑(v) ≤ (25 / 36) (∑_{i ≥ 2} √σ_i)²` (`main.tex` lines 669–687).
- status: pending · parents: [fivespheredata-pass-sound]
- children: [fivesums-below-v1, fivesums-below-v2, fivesums-below-v3, fivesums-below-v4, fivesums-below-v5, fivesums-below-v-mono, boxunit-pos, massof-le, rootlo-sub-le, sum-sqrt-sub-le-sum-sqrt]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-moment-box
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.moment_box
- prose: The left side of `eq:momentfive` is at least `W` (`main.tex` lines 756–770).
- status: pending · parents: [fivespheredata-pass-sound]
- children: [fivespheredata-le-loss, fivespheredata-rholo-le, boxunit-pos, natdiv-le-div, natsub-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### fivespheredata-one-add-eta-mul-mass-le
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.one_add_eta_mul_mass_le
- prose: `c ≥ B_* / (N₀ H₀)`, in the form `(1 + η) B_* ≤ N₀ H₀` (`main.tex` lines 733–734).
- status: pending · parents: [fivespheredata-pass-sound, fivespheredata-eta-axis]
- children: [fivespheredata-omega-nonneg, fivespheredata-r-nonneg, fivespheredata-sq-sum-sqrt-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-range-box
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.range_box
- prose: The numbers `H₀`, `N₀ H₀` and `H₀ - t₁` of the test (`main.tex` lines 691–697), in units `1 / boxUnit`.
- status: pending · parents: [fivespheredata-pass-sound]
- children: [fivespheredata-t-zero-lt, fivespheredata-three-r-le, boxunit-pos]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### fivespheredata-reserve-le-box
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.reserve_le_box
- prose: `M₀` is at most its bound at the right end of the `r`-interval (`main.tex` lines 707–709).
- status: pending · parents: [fivespheredata-pass-sound, fivespheredata-le-loss]
- children: [fivespheredata-reserve-le, fivespheredata-rho-le-rhohi, boxunit-pos, div-le-ceildiv]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-sums-below
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.sums_below
- prose: The two lists of the test bound the partial sums (`main.tex` lines 724–728).
- status: pending · parents: [fivespheredata-pass-sound]
- children: [fivespheredata-restrow-le, fivespheredata-rho-le-one, fivespheredata-rho-le-rhohi, fivespheredata-totalrow-le, boxunit-pos, natsub-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-t-zero-ge
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.t_zero_ge
- prose: The improved lower bound for `t₁` (`main.tex` lines 773–777).
- status: proven · parents: [fivespheredata-pass-sound]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-toolarge-eq-false
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.tooLarge_eq_false
- prose: No partial sum exceeds the average bound (`main.tex` lines 729–731).
- status: pending · parents: [fivespheredata-pass-sound]
- children: [fivespheredata-rholo-le, fivesums-below-p1, fivesums-below-p2, fivesums-below-p3, fivesums-below-p4, fivesums-below-p5, fivesums-below-p6, boxunit-pos, sub-le-natsub]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivesums-below-p1
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.p1
- prose: bound for the first entry
- status: proven · parents: [fivespheredata-pass-sound, fivespheredata-massall-le, fivespheredata-toolarge-eq-false]
- audit: ac n/a (proved helper)

### fivesums-below-p5
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.p5
- prose: bound for the first five entries
- status: proven · parents: [fivespheredata-pass-sound, fivespheredata-massall-le, fivespheredata-toolarge-eq-false]
- audit: ac n/a (proved helper)

### natdiv-le-div
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.natDiv_le_div
- prose: A quotient of natural numbers is at most the real quotient.
- status: proven · parents: [fivespheredata-pass-sound, fivespheredata-eta-axis-box, fivespheredata-moment-box, massof-le, fivespheredata-rholo-le, rootlo-le, fiverow-bound-le, boxcoeff-aux]
- audit: ac YES (2026-12-17 r1)

### two-gram-le
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.two_gram_le
- prose: The determinant step of `lem:gram` (`main.tex` lines 505–510): if `β² ≤ a t`, `β² ≤ K T` and `a + 2 K = N / 2`, then `2 (1 + z)² β² ≤ N (t + (z² / 2) T)`, where `τ = z² / 2`.
- status: proven · parents: [fivespheredata-gramcoeff-mul-sigma-ge]
- audit: ac YES (2026-12-17 r1)

### harmonicladder-cubic-aux
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.cubic_aux
- prose: Only the degree-three part of `x² v` pairs with `g` (`main.tex` line 637).
- status: pending · parents: [harmonicladder-cubic-le, harmonicladder-cubic-le-of-orthogonal]
- children: [harmonicladder-abs-inner-le-proj]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### harmonicladder-up-one-le
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.up_one_le
- prose: `‖up φ‖² ≤ (5 / 24) ‖φ‖²` on degree one (`b_1² ≤ 5 / 24`, `main.tex` line 607).
- status: pending · parents: [harmonicladder-cubic-le, harmonicladder-down-two-le, harmonicladder-up-up-two-le]
- children: [harmonicladder-down-one-le, harmonicladder-identity]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### harmonicladder-up-two-le
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.up_two_le
- prose: `‖up φ‖² ≤ (9 / 40) ‖φ‖²` on degree two (`b_2² ≤ 9 / 40`, `main.tex` line 607).
- status: pending · parents: [harmonicladder-cubic-le, harmonicladder-down-three-le]
- children: [harmonicladder-down-two-le, harmonicladder-identity]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### memlp-top-inner-sphere
- decl: HarmonicMap/Defs/HarmonicLadder.lean:HarmonicMap.memLp_top_inner_sphere
- prose: The coordinate `ξ ↦ ⟨ξ, e⟩` is bounded on the sphere.
- status: proven · parents: [exists-linear-mem, degreecurrent-zero]
- audit: ac YES (2026-12-17 r1)

### norm-spheremul-le
- decl: HarmonicMap/Sphere/SphereMul.lean:HarmonicMap.norm_sphereMul_le
- prose: LEAF (proved 2026-12-17). `sphereMul` is a contraction for a unit vector.
- status: proven · parents: [sphere-harmonicladder]
- audit: ac YES (2026-12-17 r1)

### spheremul-mem-of-succ
- decl: HarmonicMap/Sphere/Ladder.lean:HarmonicMap.sphereMul_mem_of_succ
- prose: Degree `l + 1` of the ladder.
- status: pending · parents: [sphere-harmonicladder]
- children: [coefn-spheremul, exists-harmonicpoly-of-mem, exists-inner-mul-harmonicpoly, exists-mem-of-harmonicpoly, inner-eq-integral-of-aeeq, sphere-ladder-identity]
- sketch: Represent φ by a polynomial P, write xP = G + |x|²Q, take the classes of G and Q; sphere_ladder_identity.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### spheremul-mem-of-zero
- decl: HarmonicMap/Sphere/SphereMul.lean:HarmonicMap.sphereMul_mem_of_zero
- prose: LEAF (proved 2026-12-17). Degree zero of the ladder: `x · const` is a linear form and `(d + 1) ∫ x² = 1`.
- status: proven · parents: [sphere-harmonicladder]
- audit: ac YES (2026-12-17 r1)

### spheremul-symm
- decl: HarmonicMap/Sphere/SphereMul.lean:HarmonicMap.sphereMul_symm
- prose: `sphereMul` is symmetric.
- status: pending · parents: [sphere-harmonicladder, inner-degreestep-add-comm, inner-degreestep-left, sum-normsq-degreestep-add]
- children: [coefn-spheremul, inner-eq-integral-of-aeeq]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### harmonicladder-identity
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.identity
- prose: The energy identity for given parts, `d = 5`.
- status: pending · parents: [harmonicladder-cubic-le-of-orthogonal, harmonicladder-up-one-le, harmonicladder-up-two-le, harmonicladder-identity-polar, harmonicladder-norm-sq-three-le, harmonicladder-up-up-two-le]
- children: [harmonicladder-parts-unique]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### harmonicladder-identity-polar
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.identity_polar
- prose: Polarization of the energy identity on degree one.
- status: pending · parents: [harmonicladder-cubic-le-of-orthogonal]
- children: [harmonicladder-identity]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### harmonicladder-inner-eq-zero
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.inner_eq_zero
- prose: Orthogonality of different degrees, with the degrees inferred.
- status: proven · parents: [harmonicladder-cubic-le-of-orthogonal, harmonicladder-down-one-le, harmonicladder-down-two-le, harmonicladder-parts-unique, harmonicladder-quadratic-le, harmonicladder-norm-sq-add, harmonicladder-quadratic-core, harmonicladder-up-up-two-le, harmonicladder-down-three-le]
- audit: ac n/a (proved helper)

### harmonicladder-sq-le-of-adjoint
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.sq_le_of_adjoint
- prose: A bound for the upward part gives the same bound for the downward part, its adjoint.
- status: proven · parents: [harmonicladder-cubic-le-of-orthogonal, harmonicladder-down-one-le, harmonicladder-down-two-le, harmonicladder-down-three-le]
- audit: ac n/a (proved helper)

### harmonicladder-quadratic-le-of-eq
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.quadratic_le_of_eq
- prose: `quadratic_le` with names for all the numbers, for use with concrete projections.
- status: pending · parents: [sphere-quadratic-moment-le]
- children: [harmonicladder-quadratic-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### exists-class-with-moments
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.exists_class_with_moments
- prose: From functions to `L²` classes: the class `γ` of `g` with all quantities that enter `HarmonicLadder.quadratic_le`.
- status: pending · parents: [sphere-quadratic-moment-le]
- children: [inner-eq-integral-of-aeeq, inner-tolp-eq-zero-of-one, inner-tolp-eq-zero-of-zero, memlp-sphere-of-continuouson, norm-sq-proj-one, norm-sq-proj-tolp, norm-sq-tolp-integral, spheremul-tolp]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### weighted-tail-le
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.weighted_tail_le
- prose: LEAF (proved 2026-12-17). The weighted tail of the Parseval series of `∫ |∇g|² - 12 ∫ g²`: the eigenvalues of `S⁵` are `12, 21, 32, 45, 60, …` in degrees `2, 3, 4, 5, 6, …` (`main.tex` lines 616 and 629–630).
- status: proven · parents: [sphere-quadratic-moment-le]
- audit: ac YES (2026-12-17 r1)

### exists-mem-of-harmonicpoly
- decl: HarmonicMap/Sphere/HarmonicPoly.lean:HarmonicMap.exists_mem_of_harmonicPoly
- prose: LEAF (proved 2026-12-17). The restriction of a harmonic homogeneous polynomial of degree `j`, as an element of `sphericalHarmonic d j`.
- status: proven · parents: [sphere-inner-sq-mul-inner-sq, spheremul-mem-of-succ, coeff-harmonicproj-one, degreestep-ae-eq-pderiv, inner-harmonicproj-angularderiv-poly, exists-harmonicproj-zero]
- audit: ac YES (2026-12-17 r1)

### normsq-rotation-le
- decl: HarmonicMap/Link/SingleField.lean:HarmonicMap.normSq_rotation_le
- prose: LEAF (proved 2026-12-17). `|K_b x|² ≤ (|m|² - ⟨b, m⟩²) |x|²` for `K_b = b mᵗ - m bᵗ` and a unit vector `b` (`main.tex` lines 384–385, the operator norm).
- status: proven · parents: [normsq-linktestfield-le]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-eta-axis
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.eta_axis
- prose: `eq:etaaxis` (`main.tex` lines 736–754) with arbitrary lower bounds `v ≤ 𝓑(σ_2, …, σ_6)`, `b ≤ 𝓑(σ_1, …, σ_6)`, `q ≤ σ_1 + ⋯ + σ_5` and upper bounds `D ≥ H₀ - t₁`, `M ≥ N₀ H₀`.
- status: pending · parents: [fivespheredata-eta-axis-box]
- children: [fivespheredata-omega-nonneg, fivespheredata-one-add-eta-mul-mass-le, fivespheredata-rest-factors-pos, fivespheredata-sum-rest]
- sketch: (1+η)v ≤ (N₀−a₁)(D−16ω) (sum_rest), 16ω ≥ xηD with x = 16bq/(6MD), then (1+(1+x)η)(1−xη) ≤ 1+η.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### le-of-moment-bound
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.le_of_moment_bound
- prose: The last test (`main.tex` lines 761–770), with the actual `K` in place of `K ≥ 8`: if `36 y + K η ≤ Y` and `W ≤ 24 (89 y / 50 + √(2 η y / 3))`, then `K W (75 W - 89 Y) ≤ 200 Y²` as soon as `89 Y < 75 W`.
- status: proven · parents: [fivespheredata-last-test-box]
- audit: ac YES (2026-12-17 r1)

### fivesums-below-p2
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.p2
- prose: bound for the first two entries
- status: proven · parents: [fivespheredata-massall-le, fivespheredata-toolarge-eq-false]
- audit: ac n/a (proved helper)

### fivesums-below-p3
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.p3
- prose: bound for the first three entries
- status: proven · parents: [fivespheredata-massall-le, fivespheredata-toolarge-eq-false]
- audit: ac n/a (proved helper)

### fivesums-below-p4
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.p4
- prose: bound for the first four entries
- status: proven · parents: [fivespheredata-massall-le, fivespheredata-toolarge-eq-false]
- audit: ac n/a (proved helper)

### fivesums-below-p6
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.p6
- prose: bound for all entries
- status: proven · parents: [fivespheredata-massall-le, fivespheredata-toolarge-eq-false]
- audit: ac n/a (proved helper)

### fivesums-below-p-mono
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.p_mono
- prose: the list `p` increases
- status: proven · parents: [fivespheredata-massall-le]
- audit: ac n/a (proved helper)

### massof-le
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.massOf_le
- prose: `massOf` is at most `(25 / 36) S²` in units `1 / boxUnit`.
- status: pending · parents: [fivespheredata-massall-le, fivespheredata-massrest-le]
- children: [boxunit-pos, natdiv-le-div]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### rootlo-sub-le
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.rootLo_sub_le
- prose: One step of a list of the test: `rootLo (n' - n)` is at most the root of the increment.
- status: pending · parents: [fivespheredata-massall-le, fivespheredata-massrest-le]
- children: [boxunit-pos, rootlo-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### sum-sqrt-sub-le-sum-sqrt
- decl: HarmonicMap/FiveSphere/RootSum.lean:HarmonicMap.sum_sqrt_sub_le_sum_sqrt
- prose: Lower bounds from partial sums (`main.tex` lines 670–678). If `0 ≤ z_0 ≤ z_1 ≤ ⋯`, `0 = P_0 ≤ P_1 ≤ ⋯` and `P_i ≤ z_0 + ⋯ + z_{i-1}`, then `∑ √(P_{i+1} - P_i) ≤ ∑ √z_i`. The increments of `P` need no ordering.
- status: proven · parents: [fivespheredata-massall-le, fivespheredata-massrest-le]
- audit: ac YES (2026-12-17 r1)

### fivesums-below-v1
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.v1
- prose: bound for the second entry
- status: proven · parents: [fivespheredata-massrest-le]
- audit: ac n/a (proved helper)

### fivesums-below-v2
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.v2
- prose: bound for entries two and three
- status: proven · parents: [fivespheredata-massrest-le]
- audit: ac n/a (proved helper)

### fivesums-below-v3
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.v3
- prose: bound for entries two to four
- status: proven · parents: [fivespheredata-massrest-le]
- audit: ac n/a (proved helper)

### fivesums-below-v4
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.v4
- prose: bound for entries two to five
- status: proven · parents: [fivespheredata-massrest-le]
- audit: ac n/a (proved helper)

### fivesums-below-v5
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.v5
- prose: bound for entries two to six
- status: proven · parents: [fivespheredata-massrest-le]
- audit: ac n/a (proved helper)

### fivesums-below-v-mono
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSums.Below.v_mono
- prose: the list `v` increases
- status: proven · parents: [fivespheredata-massrest-le]
- audit: ac n/a (proved helper)

### fivespheredata-le-loss
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.le_loss
- prose: The quantities subtracted in `eq:momentfive` are at most `loss` (`main.tex` lines 756–760).
- status: pending · parents: [fivespheredata-moment-box]
- children: [fivespheredata-le-fhi, fivespheredata-reserve-le-box, fivespheredata-rholo-le, fivespheredata-rho-le-one, fivespheredata-seven-rho-le, boxunit-pos, div-le-ceildiv, sqrt-le-roothi, sub-le-natsub]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-rholo-le
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.rhoLo_le
- prose: `R ≤ ρ` (`main.tex` line 696).
- status: pending · parents: [fivespheredata-moment-box, fivespheredata-toolarge-eq-false, fivespheredata-le-loss]
- children: [fivespheredata-r-nonneg, fivespheredata-rho-nonneg, boxunit-pos, natdiv-le-div]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### natsub-le
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.natSub_le
- prose: A truncated difference is at most any nonnegative number that bounds the real difference.
- status: proven · parents: [fivespheredata-moment-box, fivespheredata-sums-below, fiverow-bound-le]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-t-zero-lt
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.t_zero_lt
- prose: `H₀ - t₁ > 0` (`main.tex` lines 709–711).
- status: pending · parents: [fivespheredata-range-box]
- children: [fivespheredata-omega-nonneg, fivespheredata-rest-factors-pos]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-reserve-le
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.reserve_le
- prose: `eq:reserve` (`main.tex` lines 543–546): the expense of the last five coordinates.
- status: proven · parents: [fivespheredata-reserve-le-box, fivespheredata-restrow-le]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-rho-le-rhohi
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.rho_le_rhoHi
- prose: `ρ ≤ r (1 - j) / 7 ≤ S` at the right end of the `r`-interval.
- status: pending · parents: [fivespheredata-reserve-le-box, fivespheredata-sums-below]
- children: [fivespheredata-rho-nonneg, boxunit-pos, div-le-ceildiv]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### div-le-ceildiv
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.div_le_ceilDiv
- prose: `ceilDiv` is an upper bound for the quotient.
- status: proven · parents: [fivespheredata-reserve-le-box, fivespheredata-le-loss, fivespheredata-rho-le-rhohi, fivespheredata-restrow-le, fivespheredata-totalrow-le, fivespheredata-le-fhi, boxcoeff-aux]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-restrow-le
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.restRow_le
- prose: The rows with the expense `M₀` bound `σ_2 + ⋯ + σ_{i+1}` (`main.tex` lines 718–728).
- status: pending · parents: [fivespheredata-sums-below]
- children: [fiverow-bound-le, fivespheredata-gramcoeff-mul-sum-ge, fivespheredata-reserve-le, fivespheredata-rho-nonneg, boxunit-pos, div-le-ceildiv, gramcoeff-le-boxcoeff, one-le-gramcoeff, sub-le-natsub]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-rho-le-one
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.FiveSphereData.rho_le_one
- prose: Helper lemma, see the declaration.
- status: proven · parents: [fivespheredata-sums-below, fivespheredata-le-loss]
- audit: ac YES (2026-12-17 r1)

### fivespheredata-totalrow-le
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.totalRow_le
- prose: The rows with the total expense bound `σ_1 + ⋯ + σ_i` (`main.tex` lines 713–728).
- status: pending · parents: [fivespheredata-sums-below]
- children: [fiverow-bound-le, fivespheredata-gramcoeff-mul-sum-ge, fivespheredata-rho-nonneg, boxunit-pos, div-le-ceildiv, gramcoeff-le-boxcoeff, one-le-gramcoeff]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sub-le-natsub
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.sub_le_natSub
- prose: A truncated difference is at least the real difference.
- status: proven · parents: [fivespheredata-toolarge-eq-false, fivespheredata-le-loss, fivespheredata-restrow-le, boxcoeff-aux]
- audit: ac YES (2026-12-17 r1)

### harmonicladder-abs-inner-le-proj
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.abs_inner_le_proj
- prose: Cauchy–Schwarz against the component of the same degree.
- status: pending · parents: [harmonicladder-cubic-aux, harmonicladder-quadratic-le]
- children: [harmonicladder-inner-eq-inner-proj]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### harmonicladder-down-one-le
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.down_one_le
- prose: `‖down φ‖² ≤ (1 / 6) ‖φ‖²` on degree one (`x` against constants).
- status: pending · parents: [harmonicladder-up-one-le]
- children: [harmonicladder-inner-eq-zero, harmonicladder-sq-le-of-adjoint]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### harmonicladder-down-two-le
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.down_two_le
- prose: `‖down φ‖² ≤ (5 / 24) ‖φ‖²` on degree two, the adjoint of `up_one_le`.
- status: pending · parents: [harmonicladder-up-two-le]
- children: [harmonicladder-inner-eq-zero, harmonicladder-sq-le-of-adjoint, harmonicladder-up-one-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### exists-inner-mul-harmonicpoly
- decl: HarmonicMap/Sphere/HarmonicPoly.lean:HarmonicMap.exists_inner_mul_harmonicPoly
- prose: LEAF (proved 2026-12-17). `⟨x, e⟩ P = G + |x|² Q` with `G`, `Q` harmonic of degrees `l + 2`, `l`, for `P` harmonic of degree `l + 1` (`main.tex` lines 328–339 and 586–592).
- status: proven · parents: [spheremul-mem-of-succ, degreestep-ae-eq-pderiv]
- audit: ac YES (2026-12-17 r1)

### sphere-ladder-identity
- decl: HarmonicMap/Sphere/Ladder.lean:HarmonicMap.sphere_ladder_identity
- prose: The energy identity of the ladder (`main.tex` lines 593–598, summed over the basis): if `x P = G + Q` on the sphere with `P`, `G`, `Q` harmonic of degrees `l + 1`, `l + 2`, `l`, then `(2 l + d + 3) ∫ G² = ∫ P² + (2 l + d - 1) ∫ Q²`.
- status: pending · parents: [spheremul-mem-of-succ]
- children: [contdiffon-homext-evalpoly, continuous-sphere-restrict, gradinner-self, gradnormsq-homext-congr, harmonicpoly-integral-orthogonal, integrable-sphere-of-continuous, laplacian-homext-harmonic-poly, sphere-energy-inner-mul, sphere-green-identity]
- sketch: The energy of G + Q by Green and the eigenvalue equation, and the energy of xP by sphere_energy_inner_mul.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### harmonicladder-parts-unique
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.parts_unique
- prose: The two parts of `m φ` are unique.
- status: pending · parents: [harmonicladder-identity]
- children: [harmonicladder-inner-eq-zero]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### harmonicladder-quadratic-le
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.quadratic_le
- prose: The quadratic moment (`main.tex` lines 614–634, even and odd parts together). For `g` orthogonal to degrees zero and one, with the weighted tail `9 W₃ + 20 W₄ + 33 W₅ + 48 W_{≥ 6} ≤ F`, `W_j = ‖Π_j g‖²`: `‖x g‖² ≤ (23 / 200) ‖g‖² + (89 / 50) ‖Π₁(x g)‖² + F / 10`.
- status: pending · parents: [harmonicladder-quadratic-le-of-eq]
- children: [harmonicladder-abs-inner-le-proj, harmonicladder-inner-eq-inner-proj, harmonicladder-inner-eq-zero, harmonicladder-norm-sq-add, harmonicladder-quadratic-core]
- sketch: g = g₂ + g₃ + k; quadratic_core; the costs 9, 20, 33, 48.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### inner-tolp-eq-zero-of-zero
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.inner_toLp_eq_zero_of_zero
- prose: A function with mean zero is orthogonal to degree zero.
- status: pending · parents: [exists-class-with-moments]
- children: [evalpoly-homogeneous-zero-const, exists-harmonicpoly-of-mem, inner-eq-integral-of-aeeq]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### spheremul-tolp
- decl: HarmonicMap/Sphere/QuadraticMoment.lean:HarmonicMap.sphereMul_toLp
- prose: `sphereMul` of the class of `g` is represented by `x g`.
- status: pending · parents: [exists-class-with-moments]
- children: [coefn-spheremul]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### fivespheredata-rest-factors-pos
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.rest_factors_pos
- prose: The two factors in `sum_rest` (`main.tex` line 753).
- status: pending · parents: [fivespheredata-eta-axis, fivespheredata-t-zero-lt]
- children: [fivespheredata-sum-rest, fivespheredata-sum-rest-pos]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### fivespheredata-sum-rest
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.sum_rest
- prose: `eq:rootfive` for the last five coordinates with `eq:totals` (`main.tex` lines 747–752).
- status: pending · parents: [fivespheredata-eta-axis, fivespheredata-rest-factors-pos]
- children: [fivespheredata-sq-sum-sqrt-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### rootlo-le
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.rootLo_le
- prose: `rootLo x ≤ boxUnit √(x / boxUnit)`.
- status: pending · parents: [rootlo-sub-le]
- children: [le-roothi, natdiv-le-div, sqrtup-pos]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### fivespheredata-le-fhi
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.FiveSphereData.le_fHi
- prose: `f ≤ F_*` (`main.tex` line 696).
- status: pending · parents: [fivespheredata-le-loss]
- children: [fivespheredata-r-nonneg, boxunit-pos, div-le-ceildiv]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sqrt-le-roothi
- decl: HarmonicMap/FiveSphere/BoxBounds.lean:HarmonicMap.sqrt_le_rootHi
- prose: `rootHi` bounds a square root from above, in units `1 / boxUnit`.
- status: pending · parents: [fivespheredata-le-loss]
- children: [boxunit-pos, le-roothi]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### fiverow-bound-le
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.FiveRow.bound_le
- prose: One row of the box test. If the expense is affine, `κ x + μ` at `x = boxUnit · r`, and is bounded by `da`, `db` at the two ends of the interval, and if `i (1 + r) - expense ≤ A S`, then the row is a lower bound for `S`.
- status: pending · parents: [fivespheredata-restrow-le, fivespheredata-totalrow-le]
- children: [boxunit-pos, natdiv-le-div, natsub-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### gramcoeff-le-boxcoeff
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.gramCoeff_le_boxCoeff
- prose: The four rows: `boxCoeff` bounds `A_τ(N₀)` from above for `τ = 0, 1/2, 9/8, 2`, that is `z = 0, 1, 3/2, 2`.
- status: pending · parents: [fivespheredata-restrow-le, fivespheredata-totalrow-le]
- children: [boxcoeff-aux]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### one-le-gramcoeff
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.one_le_gramCoeff
- prose: `A_τ(N) ≥ 1` for `N ≥ 5` (`main.tex` lines 490 and 516–518).
- status: pending · parents: [fivespheredata-restrow-le, fivespheredata-totalrow-le]
- children: [gramcoeff-mono]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### harmonicladder-inner-eq-inner-proj
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.inner_eq_inner_proj
- prose: For `φ` of degree `j`, `⟨φ, g⟩ = ⟨φ, Π_j g⟩`.
- status: proven · parents: [harmonicladder-abs-inner-le-proj, harmonicladder-quadratic-le]
- audit: ac n/a (proved helper)

### gradnormsq-homext-congr
- decl: HarmonicMap/Sphere/Ladder.lean:HarmonicMap.gradNormSq_homExt_congr
- prose: Two functions that agree on the sphere have the same Dirichlet density on the sphere.
- status: proven · parents: [sphere-ladder-identity]
- audit: ac n/a (proved helper)

### sphere-energy-inner-mul
- decl: HarmonicMap/Sphere/EnergyProduct.lean:HarmonicMap.sphere_energy_inner_mul
- prose: LEAF (proved 2026-12-17). The energy of `⟨ξ, e⟩ g` (the product rule behind the diagonal term of `[X, x] = 1 - x²`, `main.tex` line 593): `∫ |∇(x g)|² = -∫ x² g Δg + ∫ (1 - x²) g²` for a unit vector `e`.
- status: proven · parents: [sphere-ladder-identity]
- audit: ac YES (2026-12-17 r1)

### harmonicladder-norm-sq-add
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.norm_sq_add
- prose: `‖p + q‖² = ‖p‖² + ‖q‖²` for parts of different degree.
- status: pending · parents: [harmonicladder-quadratic-le, harmonicladder-quadratic-core, harmonicladder-norm-sq-three-le, harmonicladder-up-up-two-le]
- children: [harmonicladder-inner-eq-zero]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### harmonicladder-quadratic-core
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.quadratic_core
- prose: The core of `quadratic_le`: `g = g₂ + g₃ + k` with `k` orthogonal to degrees `≤ 3` and pairing with degrees four and five through `n₄`, `n₅`.
- status: pending · parents: [harmonicladder-quadratic-le]
- children: [harmonicladder-inner-eq-zero, harmonicladder-norm-sq-add, harmonicladder-norm-sq-three-le, harmonicladder-up-up-two-le]
- sketch: Cross terms: ⟨xg₂,xg₃⟩ = 0, ⟨xg₂,xk⟩ only through degree four, ⟨xg₃,xk⟩ only through degree five.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### fivespheredata-sum-rest-pos
- decl: HarmonicMap/FiveSphere/BoxSound.lean:HarmonicMap.FiveSphereData.sum_rest_pos
- prose: The last five singular values do not all vanish (`main.tex` lines 709–711).
- status: pending · parents: [fivespheredata-rest-factors-pos]
- children: [fivespheredata-seven-rho-le, fivespheredata-three-r-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### le-roothi
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.le_rootHi
- prose: `rootHi x ≥ boxUnit √(x / boxUnit)`.
- status: pending · parents: [rootlo-le, sqrt-le-roothi]
- children: [sqrt-le-sqrtup]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sqrtup-pos
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.sqrtUp_pos
- prose: Helper lemma, see the declaration.
- status: pending · parents: [rootlo-le]
- children: [sqrtup-aux]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### boxcoeff-aux
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.boxCoeff_aux
- prose: A coefficient `A - B / N₀` rounded up, as in `boxCoeff0`, …, `boxCoeff3`.
- status: pending · parents: [gramcoeff-le-boxcoeff]
- children: [boxunit-pos, div-le-ceildiv, natdiv-le-div, sub-le-natsub]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### gramcoeff-mono
- decl: HarmonicMap/FiveSphere/Gram.lean:HarmonicMap.gramCoeff_mono
- prose: `A_τ(N)` increases with `N` (`main.tex` line 517).
- status: proven · parents: [one-le-gramcoeff]
- audit: ac YES (2026-12-17 r1)

### harmonicladder-norm-sq-three-le
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.norm_sq_three_le
- prose: `‖x φ‖² ≤ (11 / 24) ‖φ‖²` on degree three (`main.tex` line 628).
- status: pending · parents: [harmonicladder-quadratic-core]
- children: [harmonicladder-down-three-le, harmonicladder-identity, harmonicladder-norm-sq-add]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### harmonicladder-up-up-two-le
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.up_up_two_le
- prose: The degree-two facts of `main.tex` lines 611–612: with `x φ = p + q`, `q` of degree one, `‖x φ‖² = ‖φ‖² / 10 + 8 ‖q‖² / 5`, and the degree-four part `p'` of `x² φ` satisfies `‖p'‖² ≤ (3 / 200) ‖φ‖² + (9 / 50) ‖q‖²`.
- status: pending · parents: [harmonicladder-quadratic-core]
- children: [harmonicladder-identity, harmonicladder-inner-eq-zero, harmonicladder-norm-sq-add, harmonicladder-up-one-le]
- sketch: Polarized identity on degree two gives 10q' = φ + 6g, g the upward part of q; hence the norms.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sqrt-le-sqrtup
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.sqrt_le_sqrtUp
- prose: `sqrtUp n ≥ √n`: one Newton step, rounded up, stays above the root.
- status: pending · parents: [le-roothi]
- children: [sqrtup-aux]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac YES (2026-12-17 r1) · gc YES (2026-12-17 compiled)

### sqrtup-aux
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.sqrtUp_aux
- prose: The starting value of `sqrtUp` is at least the root, and so is the result.
- status: pending · parents: [sqrtup-pos, sqrt-le-sqrtup]
- children: [newtonsqrt-ge]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### harmonicladder-down-three-le
- decl: HarmonicMap/Analysis/HarmonicLadder.lean:HarmonicMap.HarmonicLadder.down_three_le
- prose: `‖down φ‖² ≤ (9 / 40) ‖φ‖²` on degree three, the adjoint of `up_two_le`.
- status: pending · parents: [harmonicladder-norm-sq-three-le]
- children: [harmonicladder-inner-eq-zero, harmonicladder-sq-le-of-adjoint, harmonicladder-up-two-le]
- sketch: see the compiled proof.
- audit: cv n/a · ds YES (2026-12-17 compiled) · ac n/a (proved helper) · gc YES (2026-12-17 compiled)

### newtonsqrt-ge
- decl: HarmonicMap/FiveSphere/Rounding.lean:HarmonicMap.newtonSqrt_ge
- prose: Every Newton step, rounded up, stays above the root.
- status: proven · parents: [sqrtup-aux]
- audit: ac n/a (proved helper)


# Headline 4 — the strain inequality, main.tex II.A.2 (part of `pr:high`, shared with Part III)

**Goal (verbatim):** Prove the II.A.2 chapter lemma (strain inequality) in HarmonicMap/SixSphere/ as stated in PART2_PLAN.md, following main.tex
Appendix II.A.2 (lines ~2714–2830). Build it as a reusable lemma, since Part III also uses it. If the proof shows the lemma needs an extra hypothesis
or a different conclusion, STOP and tell me before changing it.

**Headline:** `decl: HarmonicMap/SixSphere/Strain.lean:HarmonicMap.strain_inequality` (statement unchanged) and, for Part III,
`HarmonicMap/SixSphere/Strain.lean:HarmonicMap.strain_inequality_six`. **Started:** 2026-12-22, branch `n7-high`, same pin and conventions.

**Phase 1 complete:** 2026-12-23. 50 new nodes: 33 non-leaves with compiled glue, 2 proved helpers, 15 leaves (the 15 `sorry`s of these files); depth 9.
Audits: runs `wf_94b637a2-b53` (adversarial and degeneracy, 29 nodes) and `wf_dd9bca32-175` (completeness on 15 non-leaves, citation of the 11 reused
nodes): 55 verdicts, all PASS, 0 BLOCKING, 0 ADVISORY. No statement changed after the audit.

**Phase 2 complete:** 2026-12-23. All 15 leaves are proved, with the statements unchanged. `strain_inequality`, `strain_inequality_six` and
`strain_trace_inequality` depend only on `propext`, `Classical.choice` and `Quot.sound`. Two hypotheses are not used by the proofs: `0 ≤ M` in
`strain_scalar_le_one` and `0 ≤ C` in `strain_density_le`; they are kept, because the statements are fixed and every use has them.

**The statement is true as written.** Checked by three independent derivations of all coefficients (the orchestrator and two blind decomposers). No
extra hypothesis. `6 ≤ k` is used only for the sign of `k - 6`.

New definitions (`HarmonicMap/Defs/TensorField.lean`, for every `d`): `gramNormSq` (tr Q²), `gramField` (Q b), `tensorField` ((f P − ψ Q) b), `hessianNormSq`
(N = |∇du|²), `hessianGram` (Q : C), `tensorDensity`.

Decisions (internal; no statement of the paper is changed):
* The paper integrates |∇Q|² by parts with ΔQ. Here the weak equation of the fields Z_i (`shiftedJacobiBilin_conformalField`, proved for every d) is tested with
  ψ² Q Z_i. This gives the same identity with first derivatives only; ΔQ, Δ|∇u|² and the Ricci term never appear.
* Regularization: weights a√(e+ε) and 1/√(e+ε), e = |∇u|². (E.A5) is applied before ε → 0; the term Q : C cancels exactly, and the rest depends on ε
  only through an error at most ε(2a²e + const). So no dominated convergence, and no statement "∇F = 0 a.e. on {F = 0}".
* L Lᵗ is replaced by a Cauchy–Schwarz inequality for a symmetric trace-free family of vectors in a frame that diagonalizes FᵗF, for every d ≥ 2.
* For Part III: `derivative_estimate` is (E.A5) for any (a, b) with D₀A ≤ 1, `strain_trace_inequality` is equation (8), `strain_inequality_six` is equation (7).

Provenance: run `wf_165b5d85-d55`, two independent decompositions (both follow the paper with ΔQ and dominated convergence; same (a, b) interface, same
(E.A5), same coefficients) and two reuse searches (nothing to port; see REUSE.md). Numerical tests of the algebraic leaves found no counterexample.
The node list is generated from the compiled proofs (`.blueprint/edgesStrain.lean`, `.blueprint/mkTreeStrain.awk`), the prose from the docstrings.

### strain-inequality
- decl: HarmonicMap/SixSphere/Strain.lean:HarmonicMap.strain_inequality
- prose: (E.2). Stability of a link `u : S⁶ → S^k`, `k ≥ 6`, for the tensor test `T P` with `T = a |∇u| I - Q / |∇u|`, `a = 2/3` and `a = 7/15`. Here `j = k - 6`, `I₂ = ∫ |∇u|⁴`, `Z = ∫ |S'|²` and `U = ∫ |S'|² / |∇u|²`. The proof contains the derivative estimate (E.A5), with two polynomial inequalities on `[0, 1]`.
- status: pending · parents: [strain-inequality-six, projection-inequality, energy-variance-le]
- children: [derivative-estimate, strain-scalar-row1, strain-scalar-row2, strain-trace-inequality]
- sketch: strain_trace_inequality for (a, b) = (2/3, 5/9) and (7/15, 37/375); its hypothesis (E.A5) is derivative_estimate with strain_scalar_row₁, strain_scalar_row₂; linear arithmetic.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### strain-inequality-six
- decl: HarmonicMap/SixSphere/Strain.lean:HarmonicMap.strain_inequality_six
- prose: Equation (7) of Part III: the case `k = 6`, with the first row multiplied by `9/4`.
- status: pending · parents: []
- children: [strain-inequality]
- sketch: strain_inequality at k = 6; the first row times 9/4.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### derivative-estimate
- decl: HarmonicMap/SixSphere/Strain.lean:HarmonicMap.derivative_estimate
- prose: (E.A5) (`main.tex` lines 2769–2818): `A(q) |∇e|² ≤ b e N + 2 Q : C` on `S⁶`, with `e = |∇u|²`, `N = |∇du|²`, `q = tr Q² / e²` and `A(q) = 3a²/2 - a/2 + q/4`. `hab` is the inequality `D₀ A ≤ 1` for six numbers; it holds for the two pairs of the paper by `strain_scalar_row₁` and `strain_scalar_row₂`.
- status: pending · parents: [strain-inequality]
- children: [exists-hessian-frame, hessiangram-nonneg, hessiannormsq-nonneg, sum-sq-inner-tracefree-le]
- sketch: Diagonal frame (exists_hessian_frame). For e = 0 both sides are 0 or nonnegative. For e > 0 put s_i = |Z_i|²/e; sum_sq_inner_traceFree_le with p = b e, r = 2 bounds |∇e|²/4 by D₀/4 times the right side, and D₀ A ≤ 1 is the hypothesis on six numbers.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### strain-scalar-row1
- decl: HarmonicMap/SixSphere/StrainScalar.lean:HarmonicMap.strain_scalar_row₁
- prose: `D₀ A ≤ 1` for `(a, b) = (2/3, 5/9)`.
- status: pending · parents: [strain-inequality]
- children: [strain-quartic-row1, strain-scalar-le-one]
- sketch: strain_scalar_le_one with κ = 1.44, M = 4.80 and strain_quartic_row₁.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### strain-scalar-row2
- decl: HarmonicMap/SixSphere/StrainScalar.lean:HarmonicMap.strain_scalar_row₂
- prose: `D₀ A ≤ 1` for `(a, b) = (7/15, 37/375)`.
- status: pending · parents: [strain-inequality]
- children: [strain-quartic-row2, strain-scalar-le-one]
- sketch: strain_scalar_le_one with κ = 15/4, M = 7.74 and strain_quartic_row₂.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### strain-trace-inequality
- decl: HarmonicMap/SixSphere/Strain.lean:HarmonicMap.strain_trace_inequality
- prose: Equation (8) of Part III, for every `k ≥ 6` (`main.tex` lines 2820–2829 and 932–943). Stability for the test `T P`, `T = a |∇u| I - Q / |∇u|`, for constants `a, b ≥ 0` for which (E.A5) holds along `u`.
- status: pending · parents: [strain-inequality]
- children: [continuouson-gradnormsq, continuouson-gramnormsq, continuouson-hessiannormsq, gradnormsq-energydensity-le, gramnormsq-le, gramnormsq-nonneg, hessiangram-nonneg, hessiannormsq-nonneg, integrable-gramnormsq-div, integrable-sphere-of-continuouson-density, integrable-tensordensity, integral-hessiannormsq, isprobability-spheremeasure, strainweight-spec, strain-density-le, sum-shiftedjacobiform-tensorfield, tensorfield-islinkvariation]
- sketch: For ε > 0 test stability with the fields (a√(e+ε) P − Q/√(e+ε)) b and sum over a target basis (sum_shiftedJacobiForm_tensorField, strainWeight_spec). strain_density_le bounds the density by its limit plus ε(2a²e + const); integrate, use integral_hessianNormSq and ∫ tr Q² = I₂/6 + Z, ∫ tr Q²/e = E/6 + U, and let ε → 0 (an elementary argument, the bound is affine in ε).
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### exists-hessian-frame
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.exists_hessian_frame
- prose: The Hessian of a harmonic link in a diagonal tangent frame. `Z_i` are the columns of `F = du` and `B_ij = ∇du(e_i, e_j)`; `B` is trace-free by the harmonic map equation.
- status: pending · parents: [derivative-estimate, hessiangram-nonneg, hessiannormsq-nonneg, gradnormsq-energydensity-le]
- children: [contdiffon-conformalfield, contdiffon-homext-of-contdiffon, exists-tracefree-frame, fderiv-homext-radial-zero, fderiv-homext-conformalfield, fderiv-homext-gradnormsq, gradnormsq-homext-eq-sum-conformalfield, inner-conformalfield-eq-zero, inner-fderiv-homext-conformalfield]
- sketch: exists_traceFree_frame for L = DU(ξ), A = D²U(ξ), x = u(ξ), U = homExt u. Symmetry of A; A(ξ, a) = −L a from degree 0; ⟨x, A(v, a)⟩ = −⟨Lv, La⟩ from |U| = 1; the trace of A is ΔU = −e u.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### hessiangram-nonneg
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.hessianGram_nonneg
- prose: `0 ≤ Q : C`.
- status: pending · parents: [derivative-estimate, strain-trace-inequality]
- children: [exists-hessian-frame]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### hessiannormsq-nonneg
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.hessianNormSq_nonneg
- prose: `0 ≤ |∇du|²`.
- status: pending · parents: [derivative-estimate, strain-trace-inequality]
- children: [exists-hessian-frame]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### sum-sq-inner-tracefree-le
- decl: HarmonicMap/LinearAlgebra/TraceFree.lean:HarmonicMap.sum_sq_inner_traceFree_le
- prose: The estimate of `L Lᵗ` (`main.tex` lines 2776–2792) for the weights `p + r |Z_l|²`. With `p = b |∇u|²`, `r = 2` it gives (E.A5), and with `p = 1`, `r = 0` the inequality `|∇|∇u||² ≤ (1 - 1/d) |∇du|²`.
- status: pending · parents: [derivative-estimate, gradnormsq-energydensity-le]
- children: [sq-sum-symm-tracefree-le, sum-sq-inner-div-normsq-le]
- sketch: With v_j = ∑_i ⟨Z_i, B_ij⟩ and S = ∑ v_j² write S = ∑_l t_l, t_l = ∑_j ⟨Z_l, B_lj⟩ v_j. Bound t_l² by sq_sum_symm_traceFree_le, then Cauchy–Schwarz over l with the weights |Z_l|²/(p + r|Z_l|²) and Bessel for the orthogonal family Z.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### strain-quartic-row1
- decl: HarmonicMap/SixSphere/StrainScalar.lean:HarmonicMap.strain_quartic_row₁
- prose: LEAF. The first row, `(a, b, κ, M) = (2/3, 5/9, 1.44, 4.80)` (`main.tex` line 2810).
- status: proven · parents: [strain-scalar-row1]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### strain-scalar-le-one
- decl: HarmonicMap/SixSphere/StrainScalar.lean:HarmonicMap.strain_scalar_le_one
- prose: LEAF. `D₀ A ≤ 1` from one inequality on `[0, 1]` (`main.tex` lines 2788–2818). `hκb` is the bound for the tangent remainder of `f`, and `hpoly` the bound of `D₀ + 4 κ A` when the five smaller `s_i` are equal.
- status: proven · parents: [strain-scalar-row1, strain-scalar-row2]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### strain-quartic-row2
- decl: HarmonicMap/SixSphere/StrainScalar.lean:HarmonicMap.strain_quartic_row₂
- prose: LEAF. The second row, `(a, b, κ, M) = (7/15, 37/375, 15/4, 7.74)` (`main.tex` line 2811).
- status: proven · parents: [strain-scalar-row2]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### continuouson-gradnormsq
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.continuousOn_gradNormSq
- prose: `|∇f|²` is continuous off the origin.
- status: pending · parents: [strain-trace-inequality, continuouson-hessiannormsq, integrable-tensordensity, integral-hessiannormsq, sum-shiftedjacobiform-tensorfield, sum-integral-gradinner-conformalfield, integrable-shiftedjacobibilin, integral-gradnormsq-inner-clm, integral-inner-clm, reducedbilin-self, reducedbilin-self-clm, reducedtrace-clm, reducedtrace-self, scalarjacobibilin-const, scalarjacobiform-clm, axis-bounds, continuous-stressnormsq, normsq-firstharmonic-add-lt-of-orthogonal, projection-inequality, projection-mass-bounds, sq-linkenergy-le, two-mul-projection-energy-le, integral-sum-sq-tangentialhessian, sq-harmonic-pairing-le, sq-integral-energy-laplacian-le, sum-weight-conformalmass-le]
- children: [contdiffon-gradnormsq]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### continuouson-gramnormsq
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.continuousOn_gramNormSq
- prose: `tr Q²` is continuous off the origin.
- status: pending · parents: [strain-trace-inequality, continuouson-hessiannormsq, integrable-tensordensity, integral-hessiannormsq, sum-shiftedjacobiform-tensorfield, continuouson-hessiangram, continuous-stressnormsq, sq-integral-energy-laplacian-le]
- children: [contdiffon-conformalfield]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### continuouson-hessiannormsq
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.continuousOn_hessianNormSq
- prose: `|∇du|²` is continuous off the origin.
- status: pending · parents: [strain-trace-inequality]
- children: [contdiffon-homext-conformalfield, continuouson-gradnormsq, continuouson-gramnormsq]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### gradnormsq-energydensity-le
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.gradNormSq_energyDensity_le
- prose: `|∇|∇u||² ≤ (1 - 1/d) |∇du|²` (`main.tex` line 2786, with `5/6` for `d = 6`), multiplied by `4 |∇u|²`.
- status: pending · parents: [strain-trace-inequality]
- children: [exists-hessian-frame, sum-sq-inner-tracefree-le]
- sketch: exists_hessian_frame and sum_sq_inner_traceFree_le with p = 1, r = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### gramnormsq-le
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.gramNormSq_le
- prose: `tr Q² ≤ |∇u|⁴`.
- status: pending · parents: [strain-trace-inequality, projection-mass-bounds]
- children: [gradnormsq-homext-eq-sum-conformalfield]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### gramnormsq-nonneg
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.gramNormSq_nonneg
- prose: `0 ≤ tr Q²`.
- status: proven · parents: [strain-trace-inequality]
- audit: cv n/a · ds n/a · ac n/a (proved helper) · gc n/a

### integrable-gramnormsq-div
- decl: HarmonicMap/SixSphere/Strain.lean:HarmonicMap.integrable_gramNormSq_div
- prose: LEAF. `tr Q² / |∇u|²` is integrable: it is measurable and at most `|∇u|²`.
- status: proven · parents: [strain-trace-inequality, projection-mass-bounds]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### integrable-tensordensity
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.integrable_tensorDensity
- prose: The density is integrable.
- status: pending · parents: [strain-trace-inequality, sum-shiftedjacobiform-tensorfield]
- children: [contdiffon-gradnormsq, contdiffon-homext-of-contdiffon, continuouson-gradinner, continuouson-gradnormsq, continuouson-gramnormsq, continuouson-hessiangram, integrable-sphere-of-continuouson-density]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### integral-hessiannormsq
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.integral_hessianNormSq
- prose: The integrated Bochner identity (`main.tex` line 941): `∫ |∇du|² = ∫ |∇u|⁴ - (d - 1) E - ∫ tr Q²`. For `d = 6` it reads `∫ |∇du|² = (5/6) I₂ - 5 E - Z`.
- status: pending · parents: [strain-trace-inequality]
- children: [conformalfield-islinkvariation, contdiffon-homext-conformalfield, continuouson-gradnormsq, continuouson-gramnormsq, gradinner-self, integrable-sphere-of-continuouson-density, sum-integral-gradinner-conformalfield]
- sketch: sum_integral_gradInner_conformalField with V_i = Z_i.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### strainweight-spec
- decl: HarmonicMap/SixSphere/Strain.lean:HarmonicMap.strainWeight_spec
- prose: The regularized weights `a √(e + ε)` and `1 / √(e + ε)`: they are smooth, and their gradients on the sphere are multiples of `∇e`.
- status: pending · parents: [strain-trace-inequality]
- children: [contdiffon-gradnormsq, contdiffon-homext-of-contdiffon, gradinner-comp-comp, gradinner-self]
- sketch: Smoothness of √ and of the inverse at positive values; gradInner_comp_comp for √(t + ε) and its inverse.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### strain-density-le
- decl: HarmonicMap/SixSphere/StrainScalar.lean:HarmonicMap.strain_density_le
- prose: LEAF. The density of the test with `f = a √(e + ε)`, `ψ = 1 / √(e + ε)` at one point, for `d = 6`, `h = 25/4`. The letters stand for `e = |∇u|²`, `q = tr Q²`, `g = |∇e|²`, `N = |∇du|²`, `C = Q : C`; `hA5` is (E.A5). The term `Q : C` cancels, and everything that depends on `ε` is at most `ε` times an integrable function.
- status: proven · parents: [strain-trace-inequality]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-shiftedjacobiform-tensorfield
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.sum_shiftedJacobiForm_tensorField
- prose: The trace of `H_h` over the fields `(f P - ψ Q) b` (`main.tex` lines 2731–2752).
- status: pending · parents: [strain-trace-inequality]
- children: [contdiffon-homext-conformalfield, contdiffon-homext-gramfield, contdiffon-homext-tensorfield, continuouson-gradinner, continuouson-gradnormsq, continuouson-gramnormsq, inner-gramfield, integrable-sphere-of-continuouson-density, integrable-tensordensity, sum-gradnormsq-tensorfield, sum-integral-gradinner-conformalfield, sum-normsq-tensorfield]
- sketch: Integrate sum_gradNormSq_tensorField and sum_normSq_tensorField; replace ∑ ∫⟨dZ_i, d(ψ² Q Z_i)⟩ by the weak identity sum_integral_gradInner_conformalField.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### tensorfield-islinkvariation
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.tensorField_isLinkVariation
- prose: The fields `(f P - ψ Q) b` are admissible variations.
- status: pending · parents: [strain-trace-inequality]
- children: [contdiffon-homext-tensorfield, inner-gramfield]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### exists-tracefree-frame
- decl: HarmonicMap/LinearAlgebra/TraceFree.lean:HarmonicMap.exists_traceFree_frame
- prose: The second derivative of a harmonic link in a diagonal tangent frame, as linear algebra. Here `L` is the derivative of the degree-0 extension at `ξ`, `A` its second derivative, `x` the value, and `A v a + ⟨ξ, v⟩ L a` the derivative of `homExt Z_a` in direction `v`. The vectors `B i j = A (b_j) (b_i) + ⟨Z_i, Z_j⟩ x` are the values of `∇du` in the frame.
- status: pending · parents: [exists-hessian-frame]
- children: [exists-orthonormalbasis-diagonal, sum-apply-apply-orthonormalbasis, sum-inner-apply-orthonormalbasis, sum-normsq-apply-orthonormalbasis, sum-sq-inner-apply-orthonormalbasis]
- sketch: Orthonormal basis with first member ξ that diagonalizes (exists_orthonormalBasis_diagonal); Z_i = L b_i, B_ij = A(b_j, b_i) + ⟨Z_i, Z_j⟩ x; all sums are transported by independence of the basis, and the terms with ξ are split off.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### fderiv-homext-conformalfield
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.fderiv_homExt_conformalField
- prose: LEAF. `∂_v (homExt Z_a) = D²(homExt u)(v, a) + ⟨ξ, v⟩ Z_a` on the sphere, since `homExt Z_a = |x| Z_a`.
- status: proven · parents: [exists-hessian-frame, gradinner-smul-conformalfield, sum-inner-hessian]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### fderiv-homext-gradnormsq
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.fderiv_homExt_gradNormSq
- prose: LEAF. `∂_v e = 2 ∑_i ⟨Z_i, ∂_v Z_i⟩` for `e = |∇u|²`, all extended with degree `0`.
- status: proven · parents: [exists-hessian-frame, sum-gradnormsq-tensorfield, sum-inner-hessian]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### gradnormsq-homext-eq-sum-conformalfield
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.gradNormSq_homExt_eq_sum_conformalField
- prose: `|∇u|² = ∑_i |Z_i|²` in the standard basis.
- status: pending · parents: [exists-hessian-frame, gramnormsq-le, sum-gradnormsq-tensorfield, sum-normsq-tensorfield, exists-singular-values, gradnormsq-homext-inner-le, sq-gram-hessian-le, sum-inner-hessian]
- children: [sum-normsq-apply-orthonormalbasis]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### inner-fderiv-homext-conformalfield
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.inner_fderiv_homExt_conformalField
- prose: LEAF. `⟨u, ∂_v Z_a⟩ = -⟨Z_v, Z_a⟩`, the derivative of `⟨u, Z_a⟩ = 0`.
- status: proven · parents: [exists-hessian-frame, sum-gradnormsq-tensorfield]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sq-sum-symm-tracefree-le
- decl: HarmonicMap/LinearAlgebra/TraceFree.lean:HarmonicMap.sq_sum_symm_traceFree_le
- prose: LEAF. Cauchy–Schwarz for one row of a symmetric trace-free matrix: the trace-free symmetrization of `e_l ⊗ v` has squared norm `|v|² / 2 + (1/2 - 1/d) v_l²`.
- status: proven · parents: [sum-sq-inner-tracefree-le]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-sq-inner-div-normsq-le
- decl: HarmonicMap/LinearAlgebra/TraceFree.lean:HarmonicMap.sum_sq_inner_div_normSq_le
- prose: LEAF. Bessel for an orthogonal family; zero vectors contribute `0`.
- status: proven · parents: [sum-sq-inner-tracefree-le, projection-trace-le]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### contdiffon-homext-conformalfield
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.contDiffOn_homExt_conformalField
- prose: `homExt Z_a` is smooth off the origin.
- status: pending · parents: [continuouson-hessiannormsq, integral-hessiannormsq, sum-shiftedjacobiform-tensorfield, continuouson-hessiangram, sum-integral-gradinner-conformalfield, contdiffon-homext-gramfield, sum-gradnormsq-tensorfield, contdiffon-homext-arraycolumn, integrable-currentpairing, integral-currentpairing-self, reducedbilin-conformal, reducedbilin-eq, sum-shiftedjacobibilin-conformal, sum-shiftedjacobibilin-conformal-rotation, axis-bounds]
- children: [contdiffon-conformalfield, contdiffon-homext-of-contdiffon]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### continuouson-hessiangram
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.continuousOn_hessianGram
- prose: `Q : C` is continuous off the origin.
- status: pending · parents: [integrable-tensordensity]
- children: [contdiffon-conformalfield, contdiffon-homext-conformalfield, continuouson-gramnormsq]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### sum-integral-gradinner-conformalfield
- decl: HarmonicMap/Link/Hessian.lean:HarmonicMap.sum_integral_gradInner_conformalField
- prose: The weak form of `ΔZ_i = (d - 2 - |∇u|²) Z_i` (mod `u`), summed over the standard basis: for tangent fields `V_i`, `∑_i ∫ ⟨dZ_i, dV_i⟩ = ∫ (|∇u|² - (d - 2)) ∑_i ⟨Z_i, V_i⟩`.
- status: pending · parents: [integral-hessiannormsq, sum-shiftedjacobiform-tensorfield]
- children: [contdiffon-conformalfield, contdiffon-homext-conformalfield, continuouson-gradinner, continuouson-gradnormsq, integrable-sphere-of-continuouson-density, shiftedjacobibilin-conformalfield]
- sketch: shiftedJacobiBilin_conformalField with shift 0 for each basis vector, summed.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### gradinner-comp-comp
- decl: HarmonicMap/SixSphere/Strain.lean:HarmonicMap.gradInner_comp_comp
- prose: LEAF. The chain rule for two functions of the same scalar function.
- status: proven · parents: [strainweight-spec]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### contdiffon-homext-gramfield
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.contDiffOn_homExt_gramField
- prose: `ξ ↦ Q W(ξ)` is smooth for smooth `W`.
- status: pending · parents: [sum-shiftedjacobiform-tensorfield, contdiffon-homext-tensorfield]
- children: [contdiffon-homext-conformalfield]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### contdiffon-homext-tensorfield
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.contDiffOn_homExt_tensorField
- prose: `(f P - ψ Q) b` is smooth for smooth weights.
- status: pending · parents: [sum-shiftedjacobiform-tensorfield, tensorfield-islinkvariation]
- children: [contdiffon-homext-gramfield]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### inner-gramfield
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.inner_gramField
- prose: `u · Q b = 0`.
- status: pending · parents: [sum-shiftedjacobiform-tensorfield, tensorfield-islinkvariation]
- children: [inner-conformalfield-eq-zero]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### sum-gradnormsq-tensorfield
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.sum_gradNormSq_tensorField
- prose: Pointwise expansion of `∑_b |d((f P - ψ Q) b)|²`. The square of `d(ψ Q)` is written with `∑_i ⟨dZ_i, d(ψ² Q Z_i)⟩`, which `sum_integral_gradInner_conformalField` integrates.
- status: pending · parents: [sum-shiftedjacobiform-tensorfield]
- children: [contdiffon-homext-conformalfield, fderiv-homext-gradnormsq, fderiv-homext-smul-gramfield, fderiv-homext-tensorfield, gradnormsq-homext-eq-sum-conformalfield, inner-conformalfield-eq-zero, inner-fderiv-homext-conformalfield, sum-normsq-tensor-deriv, sum-sq-inner-apply-orthonormalbasis]
- sketch: For each direction insert the derivative formulas and the algebraic identity sum_normSq_tensor_deriv; then sum over the directions.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-normsq-tensorfield
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.sum_normSq_tensorField
- prose: `∑_b |(f P - ψ Q) b|² = k f² - 2 f ψ |∇u|² + ψ² tr Q²`.
- status: pending · parents: [sum-shiftedjacobiform-tensorfield]
- children: [gradnormsq-homext-eq-sum-conformalfield, inner-conformalfield-eq-zero, sum-normsq-tensor-deriv]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### exists-orthonormalbasis-diagonal
- decl: HarmonicMap/LinearAlgebra/OrthonormalTrace.lean:HarmonicMap.exists_orthonormalBasis_diagonal
- prose: LEAF. A unit vector `ξ` of a space of dimension `d + 1` is the first member of an orthonormal basis whose other members have pairwise orthogonal images under `L`: they are eigenvectors of the compression of `Lᵗ L` to `ξᗮ`.
- status: proven · parents: [exists-tracefree-frame, exists-singular-values]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-apply-apply-orthonormalbasis
- decl: HarmonicMap/LinearAlgebra/OrthonormalTrace.lean:HarmonicMap.sum_apply_apply_orthonormalBasis
- prose: The trace `∑_i A(e_i, e_i)` of a bilinear map does not depend on the orthonormal basis.
- status: proven · parents: [exists-tracefree-frame, sum-inner-apply-orthonormalbasis, sum-normsq-apply-orthonormalbasis]
- audit: cv n/a · ds n/a · ac n/a (proved helper) · gc n/a

### sum-inner-apply-orthonormalbasis
- decl: HarmonicMap/LinearAlgebra/OrthonormalTrace.lean:HarmonicMap.sum_inner_apply_orthonormalBasis
- prose: The Hilbert–Schmidt product `∑_i ⟨S e_i, T e_i⟩` does not depend on the orthonormal basis.
- status: pending · parents: [exists-tracefree-frame, integral-gradnormsq-inner-clm, integral-wedgepairing-comm, trace-firstharmonic-adjoint, gradinner-homext-laplacian, gradinner-scalar-eq-sum, gradinner-smul-conformalfield]
- children: [sum-apply-apply-orthonormalbasis]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### sum-normsq-apply-orthonormalbasis
- decl: HarmonicMap/LinearAlgebra/OrthonormalTrace.lean:HarmonicMap.sum_normSq_apply_orthonormalBasis
- prose: The squared Hilbert–Schmidt norm `∑_i ‖T e_i‖²` does not depend on the orthonormal basis.
- status: pending · parents: [exists-tracefree-frame, gradnormsq-homext-eq-sum-conformalfield, sum-sq-inner-apply-orthonormalbasis, sum-harmoniccomponentsq-basis, exists-singular-values, gradnormsq-homext-eq-sum-conformalfield']
- children: [sum-apply-apply-orthonormalbasis]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### sum-sq-inner-apply-orthonormalbasis
- decl: HarmonicMap/LinearAlgebra/OrthonormalTrace.lean:HarmonicMap.sum_sq_inner_apply_orthonormalBasis
- prose: `∑_i ⟨L e_i, w⟩²` does not depend on the orthonormal basis.
- status: pending · parents: [exists-tracefree-frame, sum-gradnormsq-tensorfield, exists-singular-values, gradnormsq-homext-inner]
- children: [sum-normsq-apply-orthonormalbasis]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac n/a (proved helper) · gc YES (compiled)

### fderiv-homext-smul-gramfield
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.fderiv_homExt_smul_gramField
- prose: LEAF. The derivative of `ρ Q W` in direction `v`.
- status: proven · parents: [sum-gradnormsq-tensorfield]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### fderiv-homext-tensorfield
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.fderiv_homExt_tensorField
- prose: LEAF. The derivative of `(f P - ψ Q) b` in direction `v`.
- status: proven · parents: [sum-gradnormsq-tensorfield]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-normsq-tensor-deriv
- decl: HarmonicMap/Link/TensorField.lean:HarmonicMap.sum_normSq_tensor_deriv
- prose: LEAF. One direction of the expansion of `∑_b |d((f P - ψ Q) b)|²`: `x, y` stand for `u, ∂_v u`, the families `z, z'` for `Z_i, ∂_v Z_i`, and primes for derivatives in direction `v`.
- status: proven · parents: [sum-gradnormsq-tensorfield, sum-normsq-tensorfield]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

# Headline 5 — the array formulas, main.tex II.A.1 (part of `pr:high`, shared with Part III)

**Goal:** the II.A.1 chapter lemma as stated in PART2_PLAN.md, and the facts of II.A.1 which its users need ("Then, for its users"), following
main.tex lines 2630–2712.

**Headline:** `decl: HarmonicMap/SixSphere/ArrayTrace.lean:HarmonicMap.reducedTrace_eq` (statement unchanged). **Exported to later chapters:**
`arrayForms_six` ((E.A3) at d = 6), `reducedTrace_add_smul`, `reducedTrace_self`, `reducedBilin_const`, `reducedBilin_conformal`,
`integral_currentPairing_comm`, `integral_currentPairing_clm_bounds` ((E.A4)), `integrable_currentPairing`. **Started:** 2026-12-23, branch
`n7-high`, same pin and conventions.

**Complete:** 2026-12-23. All 113 nodes are proved; every declaration of this tree has the axioms `propext`, `Classical.choice`, `Quot.sound` only.
The tree was first written with 16 open leaves (commit `26c2cf8`) and audited in that state (run `wf_f7019238-478`: adversarial, degeneracy and
completeness checks, 54 verdicts, all PASS, 0 BLOCKING, 0 ADVISORY); the proofs were then installed with every audited statement unchanged.
Independent review of the installed proofs and comparison with the paper: run `wf_9f052ef6-1c4`, 21 PASS, no finding.

**The statements are true as written**, for every d, k and all real r, h; no extra hypothesis. Three independent derivations of all coefficients (the
orchestrator and two blind decomposers, run `wf_187a877b-4fd`), and exact tests in rational arithmetic: `reducedTrace_eq`, (E.A3) and the symmetry of
the current on the identity of S² and on the Hopf map S³ → S², with r = 7/3, h = 5/4 and random f, L; (E.A4) on random harmonic fields for d = 1, 2, 3.

New definitions (every d): `scalarJacobiBilin`, `reducedBilin`, `wedgePairing` in `HarmonicMap/Defs/ArrayPairing.lean`; `angularDeriv`, `currentOperator` (𝒯),
`degreeStep` (φ ↦ Π_j(ξ_b φ)), `degreePart`, `degreeCurrent` in `HarmonicMap/Defs/CurrentOperator.lean`.

Decisions (internal; no statement of the paper is changed):
* One polarized formula, `reducedBilin_eq`, contains all pairings of (E.A1) and (E.A2); the special cases follow from it.
* Traces over the source are written in an arbitrary orthonormal basis e, so they apply in a singular frame of A.
* The ladder identity is polarized in an abstract Hilbert space (`HarmonicMap/Analysis/LadderSplit.lean`) and then applied to L²(S^d).
* (E.A4) without eigenvectors. The paper finds the eigenvalues j+d−1, −j, 1 of 𝒯. Here the ladder identity, polarized in the function and in the
  coordinate, gives the exact contribution of degree j: ‖U_j‖² + (2j+d−3) ‖Π_{j−1}(ξ·U_j)‖² − (2j+d+1) ‖Π_{j+1}(ξ·U_j)‖². At d = 6 this is the formula for ℓ_j
  in II.B.3 (line 3232). The bounds −j and j+d−1 are Cauchy–Schwarz for the arrays Π_{j∓1}(ξ_b U_i).

The node list is generated from the compiled proofs (`.blueprint/edgesArray.lean`, `.blueprint/mkTree2.awk`, `.blueprint/arraySketch.tsv`), the prose from
the docstrings.

### reducedtrace-eq
- decl: HarmonicMap/SixSphere/ArrayTrace.lean:HarmonicMap.reducedTrace_eq
- prose: (E.A1)–(E.A2). The reduced trace of `Y_f + C_L` for a harmonic link `u : S^d → S^k`: `H^{[r]}(Y_f + C_L) = ∫ (|df|² + h |f|²) + (r - 1) ∫ (|∇q|² + (h - |∇u|²) q²)` `+ 2 δ₀ ∫ ⟨u ∧ du, f ∧ dL⟩ + δ₀ ∫ |C_L|²`, with `q = u · f` and `δ₀ = h - d + 2`. Stability is not used. For `d = 6` and `h = 25/4`, `δ₀ = 9/4`.
- status: proven · parents: []
- children: [gradinner-self, reducedbilin-diag, reducedbilin-eq, scalarjacobibilin-self]
- sketch: The diagonal f = g, L = M of reducedBilin_eq.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### arrayforms-six
- decl: HarmonicMap/SixSphere/ArrayTrace.lean:HarmonicMap.arrayForms_six
- prose: (E.A3) in the numbers of the paper: `d = 6`, `h = 25/4`, `δ₀ = 9/4`. For `P = Y_u`, `Y_L` and `C_M`: `H(P, Y_L + C_M) = (12 + r/4)/7 A : L + (13.5/7) A : M`, and `H(Y_L) = (1.75 + .75 (r - 1)) |L|² + (r - 1) (∫ |Lᵗ u|² - ℒ_L) - 5.25 (r - 1) p_L`.
- status: proven · parents: [matched-trace-le, second-test-nonneg]
- children: [reducedbilin-self-clm, reducedtrace-clm]
- sketch: reducedBilin_self_clm and reducedTrace_clm at d = 6, h = 25/4.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedtrace-add-smul
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.reducedTrace_add_smul
- prose: `H^{[r]}(W + t W') = H^{[r]}(W) + 2 t H^{[r]}(W, W') + t² H^{[r]}(W')`.
- status: proven · parents: [first-test-nonneg, second-test-nonneg]
- children: [reducedbilin-add-smul-left, reducedbilin-comm, reducedbilin-diag]
- sketch: Linearity in both arguments and symmetry.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedtrace-self
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.reducedTrace_self
- prose: (E.A1), last formula: `H^{[r]}(P) = r h - (r - 2) E`.
- status: proven · parents: [first-test-nonneg, second-test-nonneg]
- children: [continuouson-gradnormsq, integrable-sphere-of-continuouson-density, isprobability-spheremeasure, reducedbilin-diag, reducedbilin-self]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-const
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.reducedBilin_const
- prose: `H^{[r]}(Y_b, Y_g + C_M) = h ∫ (b · g + (r - 1) (u · b) (u · g))` for constant `b`.
- status: proven · parents: [reducedbilin-average]
- children: [integrable-inner-field, integral-currentpairing-const, reducedbilin-eq, scalarjacobibilin-const]
- sketch: reducedBilin_eq with f = b, L = 0; −Δ(u·b) = |∇u|² u·b; the current with constant b vanishes.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-conformal
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.reducedBilin_conformal
- prose: (E.A2)–(E.A3): `H(C_L, Y_g + C_M) = δ₀ (∫ ⟨u ∧ du, g ∧ dL⟩ + ∑_{i,j} (L e_i · M e_j) ∫ Z_i · Z_j)` for every orthonormal basis `e` of the source. For `M = L` with `L e_i` orthogonal and `g = 0` this is `δ₀ ∑_i G_i L_i²`, `G_i = ∫ |Z_i|²`. The trace dimension `r` does not enter.
- status: proven · parents: [reducedbilin-matched]
- children: [contdiffon-homext-conformalfield, integrable-inner-field, reducedbilin-eq, sum-inner-conformalfield-adjoint]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-currentpairing-comm
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.integral_currentPairing_comm
- prose: `∫ ⟨u ∧ du, Mξ ∧ d(Lξ)⟩` is symmetric in `L, M`.
- status: proven · parents: []
- children: [contdiffon-homext-clm, integral-wedgepairing-comm, wedgepairing-clm]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-currentpairing-clm-bounds
- decl: HarmonicMap/Link/ArrayCurrent.lean:HarmonicMap.integral_currentPairing_clm_bounds
- prose: The current of a link by degrees: the first harmonic contributes `((A : L)² - ∑ (A e_i · L e_j) (A e_j · L e_i)) / (d + 1)`, and degree `j ≥ 2` contributes between `-j m_j` and `(j + d - 1) m_j`, `m_j = ∑_i ‖Π_j(u · L e_i)‖²`. Used in II.1.3, II.5.2 and II.D.1.
- status: proven · parents: [matched-trace-le]
- children: [contdiffon-homext-clm-comp, currentpairing-clm-eq, degreecurrent-bounds, degreecurrent-one, degreecurrent-zero, hassum-degreecurrent, sphere-l2-parseval, sum-harmoniccomponentsq-basis, summable-mul-harmoniccomponentsq, trace-firstharmonic-adjoint]
- sketch: hasSum_degreeCurrent for U = Lᵗu, minus the degrees 0 and 1, compared term by term with degreeCurrent_bounds.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integrable-currentpairing
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.integrable_currentPairing
- prose: `currentPairing u g L` is integrable on the sphere.
- status: proven · parents: [two-mul-integral-inner-mul-trace]
- children: [contdiffon-homext-conformalfield, contdiffon-homext-rotation, integrable-inner-field, sum-inner-conformalfield-rotation]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-diag
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.reducedBilin_diag
- prose: `H^{[r]}(W) = H^{[r]}(W, W)`.
- status: proven · parents: [reducedtrace-eq, reducedtrace-add-smul, reducedtrace-self, reducedtrace-clm, reducedbilin-average, reducedbilin-matched]
- children: [gradinner-self, shiftedjacobibilin-self]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-eq
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.reducedBilin_eq
- prose: (E.A1)–(E.A2), polarized. The pairing `H^{[r]}(Y_f + C_L, Y_g + C_M)` for a harmonic link, with `δ₀ = h - d + 2`.
- status: proven · parents: [reducedtrace-eq, reducedbilin-const, reducedbilin-conformal, reducedtrace-clm, reducedbilin-self]
- children: [contdiffon-homext-conformalfield, contdiffon-homext-rotation, shiftedjacobibilin-add-add, sum-shiftedjacobibilin-conformal, sum-shiftedjacobibilin-conformal-rotation, sum-shiftedjacobibilin-rotation]
- sketch: Split each column into Y_f b + Z_{Lᵗ b} (shiftedJacobiBilin_add_add), sum over the target basis with the three trace lemmas, and subtract k − r scalar forms: (k − 1) − (k − r) = r − 1.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### scalarjacobibilin-self
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.scalarJacobiBilin_self
- prose: `scalarJacobiForm` is the diagonal of `scalarJacobiBilin`.
- status: proven · parents: [reducedtrace-eq, reducedtrace-clm]
- children: [gradinner-self]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-self-clm
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.reducedBilin_self_clm
- prose: (E.A3), the pairings of `P` with `Y_L + C_M`, for every `d` and `h`.
- status: proven · parents: [arrayforms-six]
- children: [contdiffon-homext-clm, continuouson-gradnormsq, integrable-gradinner-add-mul, integrable-inner-field, integral-inner-clm, reducedbilin-self]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedtrace-clm
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.reducedTrace_clm
- prose: (E.A3), the square of `Y_L = Y_{Lξ}`, for every `d` and `h`.
- status: proven · parents: [arrayforms-six]
- children: [contdiffon-homext-clm, continuouson-gradnormsq, gradinner-self, integrable-inner-field, integrable-sphere-of-continuouson-density, integral-gradnormsq-clm, integral-normsq-clm, reducedbilin-diag, reducedbilin-eq, scalarjacobibilin-self, scalarjacobiform-clm]
- sketch: reducedBilin_eq with f = g = Lξ and L = M = 0; scalarJacobiForm_clm; ∫|Lξ|² = |L|²/(d+1); ∫|d(Lξ)|² = d ∫|Lξ|².
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-add-smul-left
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.reducedBilin_add_smul_left
- prose: `H^{[r]}` is linear in the first array.
- status: proven · parents: [reducedtrace-add-smul, first-test-nonneg, second-test-nonneg]
- children: [arraycolumn-add-smul, contdiffon-homext-arraycolumn, scalarjacobibilin-add-smul-left, shiftedjacobibilin-add-smul-left]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-comm
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.reducedBilin_comm
- prose: `H^{[r]}` is symmetric.
- status: proven · parents: [reducedtrace-add-smul, first-test-nonneg, second-test-nonneg]
- children: [gradinner-comm, shiftedjacobibilin-comm]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-self
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.reducedBilin_self
- prose: (E.A1), second line, with the pairing `H(P, C_M)` of (E.A3), for the array `P = Y_u`.
- status: proven · parents: [reducedtrace-self, reducedbilin-self-clm]
- children: [continuouson-gradnormsq, integrable-gradinner-add-mul, integrable-inner-field, integral-currentpairing-self, integral-gradinner-link, reducedbilin-eq, scalarjacobibilin-one]
- sketch: reducedBilin_eq with f = u, L = 0; the scalar form with argument u·u = 1; the weak equation of u; ∫ du : M = d/(d+1) A : M.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integrable-inner-field
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.integrable_inner_field
- prose: The product of two smooth fields is integrable on the sphere.
- status: proven · parents: [reducedbilin-const, reducedbilin-conformal, integrable-currentpairing, reducedbilin-self-clm, reducedtrace-clm, reducedbilin-self, sum-shiftedjacobibilin-conformal, sum-shiftedjacobibilin-conformal-rotation, integral-currentpairing-self, two-mul-integral-inner-mul-trace]
- children: [integrable-gradinner-add-mul]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-currentpairing-const
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.integral_currentPairing_const
- prose: `∫ ⟨u ∧ du, b ∧ d(Lξ)⟩ = 0` for constant `b`.
- status: proven · parents: [reducedbilin-const, reducedbilin-matched]
- children: [contdiffon-homext-clm, integral-wedgepairing-comm, wedgepairing-clm]
- sketch: Symmetry of the current (integral_wedgePairing_comm) against the constant b, whose differential is zero.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### scalarjacobibilin-const
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.scalarJacobiBilin_const
- prose: The scalar form with one argument `u · b`, `b` constant: `-Δ(u · b) = |∇u|² u · b`.
- status: proven · parents: [reducedbilin-const]
- children: [continuouson-gradnormsq, integrable-gradinner-add-mul, laplacian-homext-clm-comp-link, sphere-green-identity]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-inner-conformalfield-adjoint
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.sum_inner_conformalField_adjoint
- prose: `∑_b Z_{Lᵗ b} · Z_{Mᵗ b} = ∑_{i,j} (L e_i · M e_j) (Z_i · Z_j)` for every orthonormal basis `e` of the source.
- status: proven · parents: [reducedbilin-conformal]
- children: [conformalfield-adjoint-eq-sum]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### contdiffon-homext-clm
- decl: HarmonicMap/Calculus/LinearHomExt.lean:HarmonicMap.contDiffOn_homExt_clm
- prose: The degree-`0` extension of a linear map is smooth off the origin.
- status: proven · parents: [integral-currentpairing-comm, reducedbilin-self-clm, reducedtrace-clm, integral-currentpairing-const, integral-inner-clm, integral-gradnormsq-clm, scalarjacobiform-clm, integral-gradnormsq-inner-clm, two-mul-integral-inner-mul-trace, angularderiv-harmonicpoly, integral-mul-angularderiv, reducedbilin-average, reducedbilin-matched, second-test-nonneg]
- children: [contdiffon-homext-of-contdiffon]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-wedgepairing-comm
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.integral_wedgePairing_comm
- prose: `u ∧ du` is co-closed: `∫ ⟨u ∧ du, f ∧ dg⟩` is symmetric in `f, g`.
- status: proven · parents: [integral-currentpairing-comm, integral-currentpairing-const]
- children: [integrable-sphere-of-continuouson-density, integral-gradinner-link, sum-inner-apply-orthonormalbasis]
- sketch: with W = (u·f) g − (u·g) f the difference of the two densities is ⟨du, dW⟩ pointwise; integral_gradInner_link gives ∫⟨du, dW⟩ = ∫|∇u|² u·W, and u·W = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### wedgepairing-clm
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.wedgePairing_clm
- prose: For linear `g` the density `⟨u ∧ du, f ∧ dg⟩` is `currentPairing`.
- status: proven · parents: [integral-currentpairing-comm, integral-currentpairing-const]
- children: [conformalfield-clm, fderiv-homext-radial-zero]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### currentpairing-clm-eq
- decl: HarmonicMap/Link/ArrayCurrent.lean:HarmonicMap.currentPairing_clm_eq
- prose: `⟨u ∧ du, Lξ ∧ d(Lξ)⟩ = U · 𝒯 U` for `U = Lᵗ u`.
- status: proven · parents: [integral-currentpairing-clm-bounds]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### degreecurrent-bounds
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.degreeCurrent_bounds
- prose: The eigenvalue bounds of (E.A4): `-j ≤ 𝒯 ≤ j + d - 1` on degree `j ≥ 1`.
- status: proven · parents: [integral-currentpairing-clm-bounds]
- children: [degreecurrent-succ, harmoniccomponentsq-eq-normsq, harmonicproj-mem, vector-ladder-bounds]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### degreecurrent-one
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.degreeCurrent_one
- prose: The first harmonic contributes `((tr B)² - tr B²) / (d + 1)`, `B = firstHarmonic U`.
- status: proven · parents: [integral-currentpairing-clm-bounds]
- children: [degreecurrent-succ, degreestep-zero-ae-eq, inner-eq-integral-of-aeeq, isprobability-spheremeasure]
- sketch: degreeCurrent_succ with l = 0; Π_1 U_i = ⟨ξ, ·⟩ component of B ξ, B = firstHarmonic U; Π_0(ξ_b (Bξ)_i) = B_{ib}/(d+1) by sphere_inner_moment.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### degreecurrent-zero
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.degreeCurrent_zero
- prose: Constants do not contribute.
- status: proven · parents: [integral-currentpairing-clm-bounds, hassum-degreecurrent]
- children: [evalpoly-homogeneous-zero-const, exists-harmonicpoly-of-mem, harmoniccomponentsq-eq-normsq, harmonicproj-mem, harmonicproj-of-ae-eq, inner-eq-integral-of-aeeq, isprobability-spheremeasure, memlp-top-inner-sphere, sphere-inner-moment, spherical-harmonic-finitedimensional, sphericalharmonic-one-eq-linear]
- sketch: Π_0 U is a constant c; ‖c‖² − (d+1) ‖Π_1(ξ · c)‖² = 0 by sphere_inner_moment.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### hassum-degreecurrent
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.hasSum_degreeCurrent
- prose: (E.A4). `∫ U · 𝒯 U` is the sum of the contributions of the degrees.
- status: proven · parents: [integral-currentpairing-clm-bounds]
- children: [contdiffon-homext-clm-comp, degreecurrent-succ, degreecurrent-zero, harmonicproj-zero-angularderiv, hassum-inner-harmonicproj-angularderiv, inner-harmonicproj-angularderiv, integrable-mul-angularderiv]
- sketch: Parseval for each pair (i, b); degree 0 vanishes, degree l + 1 by inner_harmonicProj_angularDeriv and degreeCurrent_succ.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-harmoniccomponentsq-basis
- decl: HarmonicMap/Link/ArrayCurrent.lean:HarmonicMap.sum_harmonicComponentSq_basis
- prose: `∑_i ‖Π_j(U · e_i)‖²` does not depend on the orthonormal basis `e`.
- status: proven · parents: [integral-currentpairing-clm-bounds]
- children: [harmoniccomponentsq-eq-normsq, harmonicproj-inner-const, sum-normsq-apply-orthonormalbasis]
- sketch: a ↦ Π_j(U · a) is linear; sum_normSq_apply_orthonormalBasis.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### summable-mul-harmoniccomponentsq
- decl: HarmonicMap/Link/ArrayCurrent.lean:HarmonicMap.summable_mul_harmonicComponentSq
- prose: `∑_j j ‖Π_j g‖²` converges for smooth `g`.
- status: proven · parents: [integral-currentpairing-clm-bounds, matched-trace-le]
- children: [harmoniccomponentsq-nonneg, sphere-dirichlet-parseval, sphere-l2-parseval]
- sketch: j ≤ λ_j + 1; sphere_dirichlet_parseval and sphere_l2_parseval.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### trace-firstharmonic-adjoint
- decl: HarmonicMap/Link/ArrayCurrent.lean:HarmonicMap.trace_firstHarmonic_adjoint
- prose: The trace terms of the first harmonic of `Lᵗ u` in an orthonormal basis of the source.
- status: proven · parents: [integral-currentpairing-clm-bounds]
- children: [firstharmonic-adjoint, sum-inner-apply-orthonormalbasis, sum-mul-inner-eq-adjoint]
- sketch: firstHarmonic (Lᵗ u) = Lᵗ ∘ firstHarmonic u (firstHarmonic_apply), then basis independence of the two traces.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### contdiffon-homext-rotation
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.contDiffOn_homExt_rotation
- prose: `Y_f b = (u · f) b - (u · b) f` is smooth for smooth `f`.
- status: proven · parents: [integrable-currentpairing, reducedbilin-eq, sum-shiftedjacobibilin-conformal-rotation, sum-shiftedjacobibilin-rotation, contdiffon-homext-arraycolumn, rotation-islinkvariation]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-inner-conformalfield-rotation
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.sum_inner_conformalField_rotation
- prose: `∑_b Z_{Lᵗ b} · Y_g b = ⟨u ∧ du, g ∧ dL⟩`.
- status: proven · parents: [integrable-currentpairing, sum-shiftedjacobibilin-conformal-rotation]
- children: [sum-inner-conformalfield-rotation-basis]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### shiftedjacobibilin-add-add
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.shiftedJacobiBilin_add_add
- prose: `H(V + V', W + W')` in four terms.
- status: proven · parents: [reducedbilin-eq]
- children: [shiftedjacobibilin-add-left, shiftedjacobibilin-comm]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-shiftedjacobibilin-conformal
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.sum_shiftedJacobiBilin_conformal
- prose: (E.A2): `H(C_L, C_M) = δ₀ ∫ C_L : C_M`.
- status: proven · parents: [reducedbilin-eq]
- children: [conformalfield-islinkvariation, contdiffon-homext-conformalfield, integrable-inner-field, shiftedjacobibilin-conformalfield]
- sketch: shiftedJacobiBilin_conformalField for each column.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-shiftedjacobibilin-conformal-rotation
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.sum_shiftedJacobiBilin_conformal_rotation
- prose: (E.A2): `H(C_L, Y_g) = δ₀ ∫ ⟨u ∧ du, g ∧ dL⟩`, `δ₀ = h - d + 2`.
- status: proven · parents: [reducedbilin-eq]
- children: [contdiffon-homext-conformalfield, contdiffon-homext-rotation, integrable-inner-field, rotation-islinkvariation, shiftedjacobibilin-conformalfield, sum-inner-conformalfield-rotation]
- sketch: shiftedJacobiBilin_conformalField for each column, then the pointwise trace sum_inner_conformalField_rotation.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-shiftedjacobibilin-rotation
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.sum_shiftedJacobiBilin_rotation
- prose: (E.A1), polarized: `∑_b H(Y_f b, Y_g b)`.
- status: proven · parents: [reducedbilin-eq]
- children: [contdiffon-homext-rotation, integrable-gradinner-add-mul, integrable-shiftedjacobibilin, sum-gradinner-rotation, sum-inner-rotation]
- sketch: Add the pointwise traces sum_gradInner_rotation and sum_inner_rotation under the integral; the terms |∇u|² f·g cancel.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integrable-gradinner-add-mul
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.integrable_gradInner_add_mul
- prose: `∫ (⟨dV, dW⟩ + c V · W)` converges for smooth fields and a continuous weight.
- status: proven · parents: [reducedbilin-self-clm, reducedbilin-self, integrable-inner-field, scalarjacobibilin-const, sum-shiftedjacobibilin-rotation, integral-inner-clm, scalarjacobiform-clm, integrable-shiftedjacobibilin, integral-gradnormsq-inner-clm]
- children: [continuouson-gradinner, integrable-sphere-of-continuouson-density]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-inner-clm
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.integral_inner_clm
- prose: `∫ u · Lξ = (A : L) / (d + 1)` and `∫ |∇u|² u · Lξ = d (A : L) / (d + 1)`, `A = firstHarmonic u`.
- status: proven · parents: [reducedbilin-self-clm]
- children: [contdiffon-homext-clm, continuouson-gradnormsq, integrable-gradinner-add-mul, integral-gradnormsq-mul-inner-mul-inner, sphere-integral-inner-mul-inner]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-gradnormsq-clm
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.integral_gradNormSq_clm
- prose: `∫ |d(Lξ)|² = d ∫ |Lξ|²`.
- status: proven · parents: [reducedtrace-clm]
- children: [contdiffon-homext-clm, gradinner-self, laplacian-homext-linear, sphere-green-identity]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-normsq-clm
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.integral_normSq_clm
- prose: `∫ |Lξ|² = |L|² / (d + 1)`.
- status: proven · parents: [reducedtrace-clm, isometry-or-initialbounds]
- children: [sum-normsq-adjoint-eq-sphere-integral]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### scalarjacobiform-clm
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.scalarJacobiForm_clm
- prose: The scalar form of `q = u · Lξ`: `∫ (|dq|² + (h - |∇u|²) q²) = (h - 1) ∫ q² + ∫ |Lᵗ u|² - ∫ ⟨u ∧ du, Lξ ∧ d(Lξ)⟩`.
- status: proven · parents: [reducedtrace-clm]
- children: [contdiffon-homext-clm, continuouson-gradnormsq, gradinner-self, integrable-gradinner-add-mul, integral-gradnormsq-inner-clm, two-mul-integral-inner-mul-trace]
- sketch: Insert ∫|dq|² (integral_gradNormSq_inner_clm) and 2∫ q (du : L) (two_mul_integral_inner_mul_trace).
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### arraycolumn-add-smul
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.arrayColumn_add_smul
- prose: `Y_{f + t g} + C_{L + t M} = (Y_f + C_L) + t (Y_g + C_M)`.
- status: proven · parents: [reducedbilin-add-smul-left]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### contdiffon-homext-arraycolumn
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.contDiffOn_homExt_arrayColumn
- prose: The columns `(Y_f + C_L) b` are smooth.
- status: proven · parents: [reducedbilin-add-smul-left, arraycolumn-islinkvariation]
- children: [contdiffon-homext-conformalfield, contdiffon-homext-rotation]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### scalarjacobibilin-add-smul-left
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.scalarJacobiBilin_add_smul_left
- prose: The scalar form is linear in the first argument on smooth functions.
- status: proven · parents: [reducedbilin-add-smul-left]
- children: [integrable-shiftedjacobibilin]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### shiftedjacobibilin-add-smul-left
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.shiftedJacobiBilin_add_smul_left
- prose: `H` is linear in the first argument on smooth fields.
- status: proven · parents: [reducedbilin-add-smul-left, shiftedjacobibilin-add-left]
- children: [integrable-shiftedjacobibilin]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### shiftedjacobibilin-comm
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.shiftedJacobiBilin_comm
- prose: `H` is symmetric.
- status: proven · parents: [reducedbilin-comm, shiftedjacobibilin-add-add]
- children: [gradinner-comm]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-currentpairing-self
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.integral_currentPairing_self
- prose: `∫ ⟨u ∧ du, u ∧ dL⟩ = ∫ du : L = d / (d + 1) ∑_i A e_i · L e_i`, `A = firstHarmonic u`.
- status: proven · parents: [reducedbilin-self, reducedbilin-matched]
- children: [contdiffon-homext-conformalfield, currentpairing-eq-sum-basis, inner-conformalfield-eq-zero, integrable-inner-field, integral-inner-conformalfield]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-gradinner-link
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.integral_gradInner_link
- prose: `∫ ⟨du, dg⟩ = ∫ |∇u|² u · g`, the weak form of the equation of a harmonic link.
- status: proven · parents: [reducedbilin-self, integral-wedgepairing-comm, integral-gradnormsq-inner-clm, energy-mean-le, integral-gram-hessian-eq]
- children: [laplacian-homext-clm-comp-link, sphere-green-identity]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### scalarjacobibilin-one
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.scalarJacobiBilin_one
- prose: The scalar form with one argument `u · u = 1`.
- status: proven · parents: [reducedbilin-self]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### conformalfield-adjoint-eq-sum
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.conformalField_adjoint_eq_sum
- prose: `Z_{Lᵗ b} = ∑_i (b · L e_i) Z_{e_i}` for every orthonormal basis `e` of the source.
- status: proven · parents: [sum-inner-conformalfield-adjoint, sum-inner-conformalfield-rotation-basis]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### conformalfield-clm
- decl: HarmonicMap/Calculus/LinearHomExt.lean:HarmonicMap.conformalField_clm
- prose: The derivative of the degree-`0` extension of a linear map.
- status: proven · parents: [wedgepairing-clm, integral-gradnormsq-inner-clm, two-mul-integral-inner-mul-trace, angularderiv-harmonicpoly, integral-mul-angularderiv]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### degreecurrent-succ
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.degreeCurrent_succ
- prose: The degree-`(l + 1)` contribution as a form in the multiplication operators.
- status: proven · parents: [degreecurrent-bounds, degreecurrent-one, hassum-degreecurrent]
- children: [harmoniccomponentsq-eq-normsq, harmonicproj-inner-degreepart, harmonicproj-mem, vector-ladder]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### harmoniccomponentsq-eq-normsq
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.harmonicComponentSq_eq_normSq
- prose: `harmonicComponentSq` is the squared norm of `harmonicProj`.
- status: proven · parents: [degreecurrent-bounds, degreecurrent-zero, sum-harmoniccomponentsq-basis, degreecurrent-succ, harmonic-energy-le-stressmass, harmoniccomponentsq-zero, weighted-pairing-nonneg]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### harmonicproj-mem
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.harmonicProj_mem
- prose: `Π_j g` has degree `j`.
- status: proven · parents: [degreecurrent-bounds, degreecurrent-zero, degreecurrent-succ, degreestep-zero-ae-eq, harmonicproj-zero-angularderiv, inner-harmonicproj-angularderiv, exists-harmonicproj-zero, harmonic-energy-le-stressmass]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### vector-ladder-bounds
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.vector_ladder_bounds
- prose: The bounds `-(l + 1)` and `l + d` for the form of `𝒯` on degree `l + 1`.
- status: proven · parents: [degreecurrent-bounds]
- children: [inner-degreestep-add-comm, sum-normsq-degreestep]
- sketch: Cauchy–Schwarz for the array Π_l(ξ_b φ_i) and its transpose gives −(l+1); the same with Π_{l+2} and commutativity gives l + d.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### degreestep-zero-ae-eq
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.degreeStep_zero_ae_eq
- prose: The lower part of `ξ_b Π_1 U_i` is the constant `(B e_b)_i / (d + 1)`.
- status: proven · parents: [degreecurrent-one]
- children: [coeff-harmonicproj-one, degreestep-ae-eq-pderiv, evalpoly-homogeneous-one-linear, eval-pderiv-of-linear, exists-harmonicpoly-of-mem, harmonicproj-mem]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### harmonicproj-of-ae-eq
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.harmonicProj_of_ae_eq
- prose: `Π_j g = Π_j Φ` if `g` represents the class `Φ`.
- status: proven · parents: [degreecurrent-zero, hassum-inner-harmonicproj-angularderiv, harmonicproj-inner-const, harmonicproj-inner-degreepart, hassum-inner-harmonicproj]
- children: [spherical-harmonic-finitedimensional]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### harmonicproj-zero-angularderiv
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.harmonicProj_zero_angularDeriv
- prose: Degree `0`: rotations of a function have mean `0`.
- status: proven · parents: [hassum-degreecurrent]
- children: [angularderiv-harmonicpoly, exists-harmonicpoly-of-mem, harmonicproj-mem, inner-harmonicproj-angularderiv-poly]
- sketch: inner_harmonicProj_angularDeriv_poly in degree 0, where the polynomial is constant and its rotations vanish.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### hassum-inner-harmonicproj-angularderiv
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.hasSum_inner_harmonicProj_angularDeriv
- prose: Parseval for the pairing of a smooth function with a rotation of a smooth function.
- status: proven · parents: [hassum-degreecurrent]
- children: [harmonicproj-of-ae-eq, hassum-inner-starprojection, inner-eq-integral-of-aeeq, memlp-angularderiv, memlp-sphere-of-continuouson, spherical-harmonic-finitedimensional]
- sketch: hasSum_inner_orthogonalProjectionOnto for the L² classes of f and of the continuous function (ξ_i ∂_b − ξ_b ∂_i) g; norm and inner product of L² classes as integrals.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### inner-harmonicproj-angularderiv
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.inner_harmonicProj_angularDeriv
- prose: The degree-`(l + 1)` part of the pairing of `f` with a rotation of `g`, in terms of the degree-`(l + 1)` parts of `f` and `g`.
- status: proven · parents: [hassum-degreecurrent]
- children: [angularderiv-harmonicpoly, exists-harmonicpoly-of-mem, harmonicproj-mem, inner-degreestep-eq-integral, inner-harmonicproj-angularderiv-poly, integrable-sphere-of-continuous]
- sketch: Represent both projections by polynomials P, Q; move the rotation to P, project g, move it back (inner_harmonicProj_angularDeriv_poly); then ξ_a ∂_c Q through the lower parts (inner_degreeStep_eq_integral).
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integrable-mul-angularderiv
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.integrable_mul_angularDeriv
- prose: The densities `f (ξ_i ∂_b - ξ_b ∂_i) g` are integrable.
- status: proven · parents: [hassum-degreecurrent, integral-mul-angularderiv]
- children: [integrable-sphere-of-continuouson-density]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### harmonicproj-inner-const
- decl: HarmonicMap/Link/ArrayCurrent.lean:HarmonicMap.harmonicProj_inner_const
- prose: `Π_j` of a linear combination of coordinates.
- status: proven · parents: [sum-harmoniccomponentsq-basis]
- children: [contdiffon-homext-clm-comp, harmonicproj-of-ae-eq, memlp-sphere-of-continuouson, spherical-harmonic-finitedimensional]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### firstharmonic-adjoint
- decl: HarmonicMap/Link/ArrayCurrent.lean:HarmonicMap.firstHarmonic_adjoint
- prose: `firstHarmonic (Lᵗ u) = Lᵗ ∘ firstHarmonic u`.
- status: proven · parents: [trace-firstharmonic-adjoint]
- children: [firstharmonic-apply, integrable-sphere-of-continuous]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-mul-inner-eq-adjoint
- decl: HarmonicMap/Link/ArrayCurrent.lean:HarmonicMap.sum_mul_inner_eq_adjoint
- prose: `tr (S S)` for `S = Lᵗ A`, in an orthonormal basis.
- status: proven · parents: [trace-firstharmonic-adjoint]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-inner-conformalfield-rotation-basis
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.sum_inner_conformalField_rotation_basis
- prose: `∑_b Z_{Lᵗ b} · Y_g b`, in an orthonormal basis `e` of the source.
- status: proven · parents: [sum-inner-conformalfield-rotation, currentpairing-eq-sum-basis]
- children: [conformalfield-adjoint-eq-sum]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### shiftedjacobibilin-add-left
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.shiftedJacobiBilin_add_left
- prose: `H` is additive in the first argument on smooth fields.
- status: proven · parents: [shiftedjacobibilin-add-add]
- children: [shiftedjacobibilin-add-smul-left]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### rotation-islinkvariation
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.rotation_isLinkVariation
- prose: `Y_f b` is an admissible variation.
- status: proven · parents: [sum-shiftedjacobibilin-conformal-rotation, arraycolumn-islinkvariation]
- children: [contdiffon-homext-rotation]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integrable-shiftedjacobibilin
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.integrable_shiftedJacobiBilin
- prose: The densities of `H` are integrable on the sphere.
- status: proven · parents: [sum-shiftedjacobibilin-rotation, scalarjacobibilin-add-smul-left, shiftedjacobibilin-add-smul-left]
- children: [continuouson-gradnormsq, integrable-gradinner-add-mul]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-gradinner-rotation
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.sum_gradInner_rotation
- prose: `∑_b ⟨d(Y_f b), d(Y_g b)⟩ = (k - 1) ⟨dq_f, dq_g⟩ + |∇u|² f · g + ⟨df, dg⟩`, `q_f = u · f`.
- status: proven · parents: [sum-shiftedjacobibilin-rotation]
- children: [fderiv-homext-inner, fderiv-homext-rotation, inner-conformalfield-eq-zero, sum-inner-rotation-deriv]
- sketch: fderiv_homExt_rotation in each direction and sum_inner_rotation_deriv with x = u, y = ∂u, u·∂u = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-inner-rotation
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.sum_inner_rotation
- prose: `∑_b Y_f b · Y_g b = (k - 1) (u · f) (u · g) + f · g`.
- status: proven · parents: [sum-shiftedjacobibilin-rotation]
- children: [sum-inner-rotation-deriv]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-gradnormsq-inner-clm
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.integral_gradNormSq_inner_clm
- prose: `∫ |dq|² = ∫ (d + |∇u|²) q² - 2 ∫ q (du : L)` for `q = u · Lξ`, from `-Δq = (d + |∇u|²) q - 2 du : L`.
- status: proven · parents: [scalarjacobiform-clm]
- children: [conformalfield-clm, contdiffon-homext-clm, continuouson-gradinner, continuouson-gradnormsq, fderiv-homext-radial-zero, fderiv-homext-inner, integrable-gradinner-add-mul, integrable-sphere-of-continuouson-density, integral-gradinner-link, laplacian-homext-linear, sphere-green-identity, sum-inner-apply-orthonormalbasis]
- sketch: Green for q = u·Lξ; Δq = Δu·Lξ + u·Δ(Lξ) + 2 ∑_i ∂_i u · ∂_i(Lξ), with Δu = −|∇u|²u, Δ(Lξ) = −d Lξ (laplacian_homExt_linear), and the radial part of ∂_i(Lξ) killed by du(ξ) = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### two-mul-integral-inner-mul-trace
- decl: HarmonicMap/Link/ArrayLinear.lean:HarmonicMap.two_mul_integral_inner_mul_trace
- prose: `2 ∫ q (du : L) = ∫ ⟨u ∧ du, Lξ ∧ d(Lξ)⟩ + (d + 1) ∫ q² - ∫ |Lᵗ u|²`, `q = u · Lξ`: the divergence of the tangential part of `Lᵗ u`, tested with `q`.
- status: proven · parents: [scalarjacobiform-clm]
- children: [conformalfield-clm, contdiffon-homext-clm-comp, contdiffon-homext-clm, fderiv-homext-inner, integrable-currentpairing, integrable-inner-field, integrable-sphere-of-continuouson-density, sphere-integral-fderiv-homext-apply]
- sketch: sum over i of sphere_integral_fderiv_homExt_apply for the functions q (u·L e_i) in direction e_i; expand the derivative and use fderiv_homExt_inner, conformalField_clm.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### currentpairing-eq-sum-basis
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.currentPairing_eq_sum_basis
- prose: `currentPairing` in any orthonormal basis of the source.
- status: proven · parents: [integral-currentpairing-self]
- children: [sum-inner-conformalfield-rotation-basis]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### harmonicproj-inner-degreepart
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.harmonicProj_inner_degreePart
- prose: `Π_m(ξ · U_j) = ∑_i Π_m(ξ_i Π_j U_i)`.
- status: proven · parents: [degreecurrent-succ]
- children: [coefn-spheremul, harmonicproj-of-ae-eq, spherical-harmonic-finitedimensional]
- sketch: ξ · U_j = ∑_i ξ_i Π_j U_i almost everywhere, coeFn_sphereMul, linearity of the projection.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### vector-ladder
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.vector_ladder
- prose: The form of `𝒯` on degree `l + 1`. With `w = ∑_i ξ_i φ_i`, `(2l + d + 1) ∑_{i,b} (⟨Π_l ξ_i φ_i, Π_l ξ_b φ_b⟩ - ⟨Π_l ξ_b φ_i, Π_l ξ_i φ_b⟩) = ∑ ‖φ_i‖² + (2l + d - 1) ‖Π_l w‖² - (2l + d + 3) ‖Π_{l+2} w‖²`.
- status: proven · parents: [degreecurrent-succ]
- children: [inner-degreestep-sub]
- sketch: inner_degreeStep_sub for every pair (i, b), summed; the sums over pairs are squared norms.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### inner-degreestep-add-comm
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.inner_degreeStep_add_comm
- prose: Coordinates commute, and `ξ_a φ` has only the degrees `l` and `l + 2`: `⟨Π_{l+2} ξ_a φ, Π_{l+2} ξ_b ψ⟩ + ⟨Π_l ξ_a φ, Π_l ξ_b ψ⟩` is symmetric in `a, b`.
- status: proven · parents: [vector-ladder-bounds, inner-degreestep-sub]
- children: [inner-spheremul-split, spheremul-comm, spheremul-symm]
- sketch: ξ_a φ has only degrees l and l + 2 (sphereMul_mem_of_succ), so the left side is ⟨ξ_a φ, ξ_b ψ⟩ = ∫ ξ_a ξ_b φ ψ.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-normsq-degreestep
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.sum_normSq_degreeStep
- prose: `∑_b ‖Π_l(ξ_b φ)‖² = (l + 1) / (2 l + d + 1) ‖φ‖²` and `∑_b ‖Π_{l+2}(ξ_b φ)‖² = (l + d) / (2 l + d + 1) ‖φ‖²` for `φ` of degree `l + 1`.
- status: proven · parents: [vector-ladder-bounds]
- children: [ladder-polar, sum-normsq-degreestep-add]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### coeff-harmonicproj-one
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.coeff_harmonicProj_one
- prose: The first harmonic of `U_i` is `⟨ξ, a⟩` with `a_b = (B e_b)_i`, `B = firstHarmonic U`.
- status: proven · parents: [degreestep-zero-ae-eq]
- children: [contdiffon-homext-clm-comp, exists-mem-of-harmonicpoly, inner-eq-integral-of-aeeq, inner-harmonicproj-eq-integral, memlp-sphere-of-continuouson, sphere-inner-moment, sphere-integral-inner-mul-inner]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### degreestep-ae-eq-pderiv
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.degreeStep_ae_eq_pderiv
- prose: The lower part of `ξ_b φ` is `∂_b P / (2 l + d + 1)`, for `φ` of degree `l + 1` with polynomial `P`.
- status: proven · parents: [degreestep-zero-ae-eq, inner-degreestep-eq-integral]
- children: [coefn-spheremul, exists-inner-mul-harmonicpoly, exists-mem-of-harmonicpoly, laplacian-x-mul, laplacian-normsq-mul, sphere-harmonicladder, spherical-harmonic-finitedimensional, starprojection-add-of-orthogonal]
- sketch: exists_inner_mul_harmonicPoly gives ξ_b P = G + |ξ|² Q; apply the Laplacian: 2 ∂_b P = (2(d+1) + 4l) Q, so Q = ∂_b P/(2l+d+1); the projection onto degree l is Q by orthogonality.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### eval-pderiv-of-linear
- decl: HarmonicMap/Calculus/EvalPoly.lean:HarmonicMap.eval_pderiv_of_linear
- prose: The gradient of a linear polynomial.
- status: proven · parents: [degreestep-zero-ae-eq]
- children: [hasfderivat-evalpoly]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### angularderiv-harmonicpoly
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.angularDeriv_harmonicPoly
- prose: `(ξ_i ∂_b - ξ_b ∂_i) P` is a harmonic homogeneous polynomial of the same degree, and it is `angularDeriv i b P` on the sphere.
- status: proven · parents: [harmonicproj-zero-angularderiv, inner-harmonicproj-angularderiv, inner-harmonicproj-angularderiv-poly]
- children: [conformalfield-clm, contdiffon-homext-clm, hasfderivat-evalpoly, laplacian-x-mul, laplacian-pderiv]
- sketch: Δ(X_i Q) = 2 ∂_i Q + X_i ΔQ with Q = ∂_b P harmonic, and the mixed derivatives commute; on the sphere the radial parts of ξ_i ∂_b and ξ_b ∂_i cancel.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### inner-harmonicproj-angularderiv-poly
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.inner_harmonicProj_angularDeriv_poly
- prose: The degree-`j` part of the pairing of `f` with a rotation of `g`, through the polynomials `P, Q` of the degree-`j` parts of `f` and `g`.
- status: proven · parents: [harmonicproj-zero-angularderiv, inner-harmonicproj-angularderiv]
- children: [angularderiv-harmonicpoly, contdiffon-homext-evalpoly, exists-mem-of-harmonicpoly, inner-eq-integral-of-aeeq, inner-harmonicproj-eq-integral, integral-mul-angularderiv, memlp-angularderiv, memlp-sphere-of-continuouson]
- sketch: integral_mul_angularDeriv twice, for g and for the polynomial Q of Π_j g; angularDeriv_harmonicPoly keeps the degree, so g may be replaced by its projection.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### hassum-inner-starprojection
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.hasSum_inner_starProjection
- prose: Parseval for two classes in `L²(S^d)`, by degrees.
- status: proven · parents: [hassum-inner-harmonicproj-angularderiv, hassum-inner-harmonicproj]
- children: [hassum-inner-orthogonalprojection, spherical-harmonic-finitedimensional, sphericalharmonic-dense, sphericalharmonic-orthogonal]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### memlp-angularderiv
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.memLp_angularDeriv
- prose: `(ξ_i ∂_b - ξ_b ∂_i) g` is square integrable on the sphere.
- status: proven · parents: [hassum-inner-harmonicproj-angularderiv, inner-harmonicproj-angularderiv-poly]
- children: [isprobability-spheremeasure]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### inner-degreestep-eq-integral
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.inner_degreeStep_eq_integral
- prose: `(2l + d + 1) ⟨Π_l ξ_a F, Π_l ξ_c G⟩ = ∫ P ξ_a ∂_c Q` for `F, G` of degree `l + 1` with polynomials `P, Q`.
- status: proven · parents: [inner-harmonicproj-angularderiv]
- children: [coefn-spheremul, degreestep-ae-eq-pderiv, degreestep-mem, inner-degreestep-left, inner-eq-integral-of-aeeq]
- sketch: Move Π_l ξ_a to the other argument (inner_degreeStep_left); degreeStep_ae_eq_pderiv for Π_l ξ_c G.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### fderiv-homext-inner
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.fderiv_homExt_inner
- prose: `∂_v (u · f) = ∂_v u · f + u · ∂_v f`.
- status: proven · parents: [sum-gradinner-rotation, integral-gradnormsq-inner-clm, two-mul-integral-inner-mul-trace, gradnormsq-homext-inner]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### fderiv-homext-rotation
- decl: HarmonicMap/Link/Array.lean:HarmonicMap.fderiv_homExt_rotation
- prose: The derivative of `Y_f b` in direction `v`.
- status: proven · parents: [sum-gradinner-rotation]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-inner-rotation-deriv
- decl: HarmonicMap/LinearAlgebra/OrthonormalTrace.lean:HarmonicMap.sum_inner_rotation_deriv
- prose: The trace over an orthonormal basis `b` of the product of two columns `p b - (y · b) f - (x · b) f'` and `q b - (y · b) g - (x · b) g'`.
- status: proven · parents: [sum-gradinner-rotation, sum-inner-rotation]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### inner-degreestep-sub
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.inner_degreeStep_sub
- prose: The antisymmetric pairing of two lower parts, in terms of the symmetric ones.
- status: proven · parents: [vector-ladder]
- children: [inner-degreestep-add-comm, ladder-polar]
- sketch: Linear combination of ladder_polar and inner_degreeStep_add_comm.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### inner-spheremul-split
- decl: HarmonicMap/Sphere/LadderPolar.lean:HarmonicMap.inner_sphereMul_split
- prose: `⟨ξ_a φ, ξ_b ψ⟩` splits into the degrees `l` and `l + 2`.
- status: proven · parents: [inner-degreestep-add-comm, sum-normsq-degreestep-add]
- children: [ladder-split-inner, spheremul-smul, sphere-harmonicladder, spherical-harmonic-finitedimensional]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### spheremul-comm
- decl: HarmonicMap/Sphere/LadderPolar.lean:HarmonicMap.sphereMul_comm
- prose: Multiplications by coordinates commute.
- status: proven · parents: [inner-degreestep-add-comm]
- children: [coefn-spheremul]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### ladder-polar
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.ladder_polar
- prose: The ladder identity, polarized in the function and in the coordinate.
- status: proven · parents: [sum-normsq-degreestep, inner-degreestep-sub]
- children: [inner-single-single, ladder-split-polar, spheremul-add, spheremul-smul, sphere-harmonicladder, spherical-harmonic-finitedimensional]
- sketch: sphere_harmonicLadder for the unit vectors e_a and (e_a ± e_b)/√2, sphereMul is linear in the vector; polarize in φ, ψ.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-normsq-degreestep-add
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.sum_normSq_degreeStep_add
- prose: `∑_b |ξ_b φ|² = |φ|²`, split into degrees.
- status: proven · parents: [sum-normsq-degreestep]
- children: [inner-spheremul-split, spheremul-symm, sum-spheremul-spheremul]
- sketch: as before with φ = ψ, a = b; ∑_b ξ_b² = 1 on the sphere.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### inner-harmonicproj-eq-integral
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.inner_harmonicProj_eq_integral
- prose: `⟨φ, Π_j g⟩ = ∫ P g` for `φ` of degree `j` with polynomial `P`.
- status: proven · parents: [coeff-harmonicproj-one, inner-harmonicproj-angularderiv-poly, exists-harmonicproj-zero, harmonic-energy-le-stressmass]
- children: [inner-eq-integral-of-aeeq, spherical-harmonic-finitedimensional]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### laplacian-x-mul
- decl: HarmonicMap/Calculus/EvalPoly.lean:HarmonicMap.laplacian_X_mul
- prose: The Laplacian of `X_a R` for a harmonic polynomial `R`.
- status: proven · parents: [degreestep-ae-eq-pderiv, angularderiv-harmonicpoly]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### laplacian-normsq-mul
- decl: HarmonicMap/Calculus/EvalPoly.lean:HarmonicMap.laplacian_normSq_mul
- prose: The Laplacian of `|X|² Q` for a harmonic homogeneous polynomial `Q` of degree `l`.
- status: proven · parents: [degreestep-ae-eq-pderiv]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### starprojection-add-of-orthogonal
- decl: HarmonicMap/Analysis/LadderSplit.lean:HarmonicMap.starProjection_add_of_orthogonal
- prose: The projections of `p + q` onto two orthogonal subspaces containing `p` and `q`.
- status: proven · parents: [degreestep-ae-eq-pderiv, ladder-split]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### hasfderivat-evalpoly
- decl: HarmonicMap/Calculus/EvalPoly.lean:HarmonicMap.hasFDerivAt_evalPoly
- prose: The derivative of a polynomial function.
- status: proven · parents: [eval-pderiv-of-linear, angularderiv-harmonicpoly]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### laplacian-pderiv
- decl: HarmonicMap/Calculus/EvalPoly.lean:HarmonicMap.laplacian_pderiv
- prose: A derivative of a harmonic polynomial is harmonic.
- status: proven · parents: [angularderiv-harmonicpoly]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### integral-mul-angularderiv
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.integral_mul_angularDeriv
- prose: Rotations are skew-symmetric on `L²(S^d)`.
- status: proven · parents: [inner-harmonicproj-angularderiv-poly]
- children: [conformalfield-clm, contdiffon-homext-clm, integrable-mul-angularderiv, integrable-sphere-of-continuouson-density, sphere-integral-fderiv-homext-apply]
- sketch: sphere_integral_fderiv_homExt_apply for ξ_i f g in direction e_b and for ξ_b f g in direction e_i; subtract.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### degreestep-mem
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.degreeStep_mem
- prose: `Π_l ξ_a φ` has degree `l`.
- status: proven · parents: [inner-degreestep-eq-integral]
- children: [spherical-harmonic-finitedimensional]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### inner-degreestep-left
- decl: HarmonicMap/Sphere/CurrentOperator.lean:HarmonicMap.inner_degreeStep_left
- prose: `⟨Π_l ξ_a φ, ψ⟩ = ⟨φ, ξ_a ψ⟩` for `ψ` of degree `l`.
- status: proven · parents: [inner-degreestep-eq-integral]
- children: [spheremul-symm, spherical-harmonic-finitedimensional]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### ladder-split-inner
- decl: HarmonicMap/Analysis/LadderSplit.lean:HarmonicMap.ladder_split_inner
- prose: `⟨m a φ, m b ψ⟩` splits into the degrees `l` and `l + 2`.
- status: proven · parents: [inner-spheremul-split]
- children: [ladder-split]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### spheremul-smul
- decl: HarmonicMap/Sphere/LadderPolar.lean:HarmonicMap.sphereMul_smul
- prose: The multiplications by `⟨ξ, a⟩` are homogeneous in `a`.
- status: proven · parents: [inner-spheremul-split, ladder-polar]
- children: [spheremul-add-smul]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### inner-single-single
- decl: HarmonicMap/Sphere/LadderPolar.lean:HarmonicMap.inner_single_single
- prose: `⟨e_a, e_b⟩ = δ_ab`.
- status: proven · parents: [ladder-polar]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### ladder-split-polar
- decl: HarmonicMap/Analysis/LadderSplit.lean:HarmonicMap.ladder_split_polar
- prose: The ladder identity, polarized in the function and in the vector.
- status: proven · parents: [ladder-polar]
- children: [ladder-split, polarize-bilinear]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### spheremul-add
- decl: HarmonicMap/Sphere/LadderPolar.lean:HarmonicMap.sphereMul_add
- prose: The multiplications by `⟨ξ, a⟩` are additive in `a`.
- status: proven · parents: [ladder-polar]
- children: [spheremul-add-smul]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-spheremul-spheremul
- decl: HarmonicMap/Sphere/LadderPolar.lean:HarmonicMap.sum_sphereMul_sphereMul
- prose: `∑_b ξ_b (ξ_b φ) = φ`.
- status: proven · parents: [sum-normsq-degreestep-add]
- children: [coefn-spheremul]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### ladder-split
- decl: HarmonicMap/Analysis/LadderSplit.lean:HarmonicMap.ladder_split
- prose: For a family of ladders `m a`, homogeneous in the vector `a`: `m a φ` has only the degrees `l` and `l + 2` if `φ` has degree `l + 1`, and its parts satisfy the ladder identity.
- status: proven · parents: [ladder-split-inner, ladder-split-polar]
- children: [starprojection-add-of-orthogonal]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### spheremul-add-smul
- decl: HarmonicMap/Sphere/LadderPolar.lean:HarmonicMap.sphereMul_add_smul
- prose: Multiplication by `⟨ξ, a⟩` is linear in `a`.
- status: proven · parents: [spheremul-smul, spheremul-add]
- children: [coefn-spheremul]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### polarize-bilinear
- decl: HarmonicMap/Analysis/LadderSplit.lean:HarmonicMap.polarize_bilinear
- prose: Polarization of `c ‖S a φ‖² = ‖a‖² ‖φ‖² + c' ‖T a φ‖²` in both arguments.
- status: proven · parents: [ladder-split-polar]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

# Headline 6 — the projection bounds, main.tex II.A.3 (part of `pr:high`, shared with Part III)

**Goal:** the II.A.3 chapter lemma as stated in PART2_PLAN.md, following main.tex lines 2831–2875 and 978–1019.

**Headline:** `decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.projection_bounds` (statement unchanged). **For Part III:**
`HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.projection_inequality` is (E.A6), at `k = 6` equation (12) of Part III. **Written and proved:**
2026-12-23, branch `n7-high`, same pin and conventions.

**Complete:** all 37 nodes are proved; every declaration of this tree has the axioms `propext`, `Classical.choice`, `Quot.sound` only. No open leaf was
ever committed: the lemmas were proved in scratch and installed together (commit `628ea66`). Independent derivation: run `wf_0bcf31f4-0f7` (statement and
constants confirmed; its second task, a separate check of the constants, returned no result). Review of the installed proof and comparison with the paper:
run `wf_ead66d8b-640`, 12 verdicts, 0 BLOCKING, one ADVISORY (`6 ≤ E` in `prefix_two_scalar` is stronger than that lemma needs).

Decisions (internal; no statement of the paper is changed):
* Aligned eigenvalues without a trace inequality for matrices. In a basis that diagonalizes FᵗF the trace of P Q is ∑ λ_i m_i with 0 ≤ m_i ≤ 1 and
  ∑ m_i ≤ p − x (Bessel). For p = 2 it is at most x λ_1 + (1 − x)(λ_1 + λ_2), and A_2 − B_2 x = (1 − x) · 4/3 + x · 5/6, so concavity of the square root suffices.
* All integral estimates use one lemma: if h² ≤ f g pointwise, then (∫ h)² ≤ ∫ f ∫ g (`sq_integral_le_of_sq_le`). For U the quotient is 0 at critical points.
* No singular frame of A. A source axis e is paired with A e/|A e|; an orthonormal pair is rotated in its plane until the images are orthogonal.
* The minimum of T_p(y, E) over E is taken with s² = (72/49) y, where the bound is (35/144) s⁴/(1 − s)². Its convexity, and that of the bound at E = 6,
  are replaced by two tangent lines at y = .275 with rational coefficients (`tangent_minimized`, `tangent_six`).

The node list is generated from the compiled proofs (`.blueprint/edgesProjection.lean`, `.blueprint/mkTree2.awk`, `.blueprint/projectionSketch.tsv`).

### projection-bounds
- decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.projection_bounds
- prose: II.A.3. For a stable link `u : S⁶ → S^k` with `k ≥ 6` and `E ≥ 6`: the energy fraction of every target direction is less than `.394`; `l_1 < .2943 E` and `l_1 + l_2 < .55 E`, stated for all unit vectors and orthonormal pairs of the source; and `∫ (u · ū)² ≤ B (B + .055 E)`. Consumes `strain_inequality` through (E.A6).
- status: proven · parents: [isometry-or-initialbounds, normalized-energy-lt]
- children: [integral-sq-inner-le, normsq-adjoint-firstharmonic-le, normsq-firstharmonic-add-lt, normsq-firstharmonic-lt, projection-energy-lt]
- sketch: The four parts: projection_energy_lt, normSq_firstHarmonic_lt, normSq_firstHarmonic_add_lt, and integral_sq_inner_le for the direction of the mean with T < .394 and |Aᵗ b|² ≤ .2943 E: (.394 + 8 · .2943/7)/14 < .055.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-sq-inner-le
- decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.integral_sq_inner_le
- prose: `∫ (u · b)² ≤ (ū · b)² + (∫ |∇u|² (u · b)² + 8 |Aᵗ b|² / 7) / 14`, by the spectral gap (`main.tex` lines 2873–2875).
- status: proven · parents: [projection-bounds]
- children: [continuous-inner-const, continuous-sphere-restrict, energy-defect-ge, firstharmonic-apply, integrable-sphere-of-continuous, rellich-inner-link, sphere-inner-moment, sphere-pythagoras]
- sketch: energy_defect_ge and sphere_pythagoras for the function u · b.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### normsq-adjoint-firstharmonic-le
- decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.normSq_adjoint_firstHarmonic_le
- prose: `|Aᵗ b|² ≤ .2943 E |b|²`.
- status: proven · parents: [projection-bounds]
- children: [normsq-firstharmonic-lt]
- sketch: |Aᵗ b|⁴ = (b · A Aᵗ b)² ≤ |b|² |A Aᵗ b|².
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### normsq-firstharmonic-add-lt
- decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.normSq_firstHarmonic_add_lt
- prose: `l_1 + l_2 < .55 E` for every orthonormal pair of the source.
- status: proven · parents: [projection-bounds]
- children: [exists-rotation-orthogonal, normsq-firstharmonic-add-lt-of-orthogonal]
- sketch: exists_rotation_orthogonal, then the case of orthogonal images.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### normsq-firstharmonic-lt
- decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.normSq_firstHarmonic_lt
- prose: `l < .2943 E` for every source axis (`main.tex` lines 2864–2866).
- status: proven · parents: [projection-bounds, normsq-adjoint-firstharmonic-le, normsq-firstharmonic-add-lt-of-orthogonal]
- children: [axis-bounds, prefix-one-scalar, projection-inequality-one, two-mul-projection-energy-le]
- sketch: axis_bounds and projection_inequality_one: T ≥ .387, C ≥ .252 are impossible.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### projection-energy-lt
- decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.projection_energy_lt
- prose: `T < .394`: the energy fraction of a target direction (`main.tex` lines 2842–2843).
- status: proven · parents: [projection-bounds]
- children: [fraction-scalar, projection-inequality-one, two-mul-projection-energy-le]
- sketch: projection_inequality_one and the values at E = 6, C = 0, T = .394.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### continuous-inner-const
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.continuous_inner_const
- prose: `u · b` is continuous on the sphere.
- status: proven · parents: [integral-sq-inner-le, normsq-firstharmonic-add-lt-of-orthogonal, axis-bounds, two-mul-projection-energy-le, projection-inequality, projection-mass-bounds, continuous-sum-sq-inner]
- children: [continuous-sphere-restrict]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### exists-rotation-orthogonal
- decl: HarmonicMap/LinearAlgebra/PlaneRotation.lean:HarmonicMap.exists_rotation_orthogonal
- prose: Two orthonormal vectors can be rotated in their plane so that their images under `A` are orthogonal.
- status: proven · parents: [normsq-firstharmonic-add-lt]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### normsq-firstharmonic-add-lt-of-orthogonal
- decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.normSq_firstHarmonic_add_lt_of_orthogonal
- prose: `l + l' < .55 E` for two source axes with orthogonal images under `A` (`main.tex` lines 2867–2872).
- status: proven · parents: [normsq-firstharmonic-add-lt]
- children: [axis-bounds, continuouson-gradnormsq, continuous-inner-const, continuous-sphere-of-continuouson, integrable-sphere-of-continuous, normsq-firstharmonic-lt, orthonormal-pair, prefix-two-scalar, projection-inequality, tangent-minimized, tangent-six, two-mul-projection-energy-le]
- sketch: Two axes with orthogonal target axes: the tangent lines give T ≥ .597 and E T ≥ 4.28; projection_inequality for p = 2 gives T < .61, hence E > 7, and then a contradiction (prefix_two_scalar).
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### axis-bounds
- decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.axis_bounds
- prose: The pairings of a source axis `e` with the target axis `b = A e / |A e|` (`main.tex` lines 2845–2862).
- status: proven · parents: [normsq-firstharmonic-lt, normsq-firstharmonic-add-lt-of-orthogonal]
- children: [axis-scalar, conformalfield-stress, contdiffon-homext-conformalfield, continuouson-gradnormsq, continuous-inner-const, continuous-sphere-of-continuouson, continuous-sphere-restrict, integrable-sphere-of-continuous, integral-gradnormsq-mul-inner-mul-inner, integral-inner-conformalfield, isprobability-spheremeasure, sphere-inner-moment, sphere-integral-inner-mul-inner, sq-inner-conformalfield-le, sq-integral-le-of-sq-le]
- sketch: ∫ |∇u|² (u · b) ⟨ξ, e⟩ and ∫ Z_e · b are both (6/7) |A e|; Cauchy–Schwarz, the stress identity 2G + 5M = E, and axis_scalar.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### prefix-one-scalar
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.prefix_one_scalar
- prose: The first prefix bound (`main.tex` lines 2864–2866): `l ≥ .2943 E` is impossible.
- status: proven · parents: [normsq-firstharmonic-lt]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### projection-inequality-one
- decl: HarmonicMap/SixSphere/Projection.lean:HarmonicMap.projection_inequality_one
- prose: (E.A6) for one target direction.
- status: proven · parents: [normsq-firstharmonic-lt, projection-energy-lt]
- children: [projection-inequality]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### two-mul-projection-energy-le
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.two_mul_projection_energy_le
- prose: For a unit vector `b`: `∫ |∇u|² (u · b)² ≤ E / 2`.
- status: proven · parents: [normsq-firstharmonic-lt, projection-energy-lt, normsq-firstharmonic-add-lt-of-orthogonal, projection-inequality]
- children: [continuouson-gradnormsq, continuous-inner-const, continuous-sphere-of-continuouson, gradnormsq-homext-inner-le, integrable-sphere-of-continuous, integrable-sphere-of-continuouson-density, rellich-inner-link]
- sketch: |d(u · b)|² ≤ |∇u|² (1 − (u · b)²), integrated with rellich_inner_link.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### fraction-scalar
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.fraction_scalar
- prose: `T < .394` for one target direction (`main.tex` lines 2842–2843).
- status: proven · parents: [projection-energy-lt]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### continuous-sphere-of-continuouson
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.continuous_sphere_of_continuousOn
- prose: A function continuous off the origin is continuous on the sphere.
- status: proven · parents: [normsq-firstharmonic-add-lt-of-orthogonal, axis-bounds, two-mul-projection-energy-le, projection-inequality, projection-mass-bounds, sq-linkenergy-le, continuous-stressnormsq, sq-harmonic-pairing-le, sum-weight-conformalmass-le]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### orthonormal-pair
- decl: HarmonicMap/LinearAlgebra/PlaneRotation.lean:HarmonicMap.orthonormal_pair
- prose: Two orthogonal unit vectors as an orthonormal family.
- status: proven · parents: [normsq-firstharmonic-add-lt-of-orthogonal]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### prefix-two-scalar
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.prefix_two_scalar
- prose: The second prefix bound (`main.tex` lines 2867–2872): `l₁ + l₂ ≥ .55 E` is impossible.
- status: proven · parents: [normsq-firstharmonic-add-lt-of-orthogonal]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### projection-inequality
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.projection_inequality
- prose: (E.A6) for a target projection of rank `p = 1, 2` with `7 T > p`, for every `k ≥ 6`. Here `C = ∫ x`, `T = ∫ |∇u|² x / E`, `x = ∑_a (u · b_a)²`; for `k = 6` this is equation (12) of Part III.
- status: proven · parents: [normsq-firstharmonic-add-lt-of-orthogonal, projection-inequality-one]
- children: [continuouson-gradnormsq, continuous-inner-const, continuous-sphere-of-continuouson, integrable-sphere-of-continuous, projection-mass-bounds, projection-scalar, sq-linkenergy-le, strain-inequality, stressnormsq-nonneg, two-mul-projection-energy-le]
- sketch: projection_mass_bounds, the second row of strain_inequality, E² ≤ I₂ and T ≤ p/2, combined in projection_scalar.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### tangent-minimized
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.tangent_minimized
- prose: A tangent line for the bound minimized over `E`, at `l / E = .275`.
- status: proven · parents: [normsq-firstharmonic-add-lt-of-orthogonal]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### tangent-six
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.tangent_six
- prose: A tangent line for the bound at `E = 6`, at `l / E = .275`.
- status: proven · parents: [normsq-firstharmonic-add-lt-of-orthogonal]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### axis-scalar
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.axis_scalar
- prose: The information on one source axis `e` with `l = |A e|² > 0` (`main.tex` lines 2845–2862): `w = ∫ |∇u|² (u · b)²` and `c = ∫ (u · b)²` for `b = A e / |A e|`, `G = ∫ |Z_e|²` and `M = ∫ |∇u|² ⟨ξ, e⟩²`. With `s² = (72/49) l / E` the bound minimized over `E` is the first statement; the last one is the bound at `E = 6`, with positive denominator.
- status: proven · parents: [axis-bounds]
- children: [pos-right-of-mul-pos]
- sketch: Eliminate M and G; with q = 1 − l/7 the bound for all E ≥ 6 follows from (q − s)² ≥ 0, the one at E = 6 by monotonicity in q.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sq-inner-conformalfield-le
- decl: HarmonicMap/Link/SingularValues.lean:HarmonicMap.sq_inner_conformalField_le
- prose: `(Z_v · b)² ≤ |Z_v|² (1 - (u · b)²)` for a unit vector `b`.
- status: proven · parents: [axis-bounds, gradnormsq-homext-inner-le]
- children: [inner-conformalfield-eq-zero]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sq-integral-le-of-sq-le
- decl: HarmonicMap/Analysis/IntegralCauchySchwarz.lean:HarmonicMap.sq_integral_le_of_sq_le
- prose: Cauchy–Schwarz for integrals, from the pointwise inequality `h² ≤ f g`.
- status: proven · parents: [axis-bounds, projection-mass-bounds, sq-linkenergy-le, sq-integral-energy-laplacian-le, sq-integral-mean-linear-le, sum-weight-conformalmass-le]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### gradnormsq-homext-inner-le
- decl: HarmonicMap/Link/SingularValues.lean:HarmonicMap.gradNormSq_homExt_inner_le
- prose: `|d(u · b)|² ≤ |∇u|² (1 - (u · b)²)` for a unit vector `b`.
- status: proven · parents: [two-mul-projection-energy-le]
- children: [gradnormsq-homext-eq-sum-conformalfield, gradnormsq-homext-inner, sq-inner-conformalfield-le]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### projection-mass-bounds
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.projection_mass_bounds
- prose: The integrated trace bound against `Z` and `U` (`main.tex` lines 1002–1004), with `C = ∫ x`, `w = ∫ |∇u|² x`, `x = ∑_a (u · b_a)²`.
- status: proven · parents: [projection-inequality]
- children: [continuouson-gradnormsq, continuous-inner-const, continuous-sphere-of-continuouson, continuous-stressnormsq, continuous-sum-sq-inner, gramnormsq-le, integrable-gramnormsq-div, integrable-sphere-of-continuous, integrable-sphere-of-continuouson-density, isprobability-spheremeasure, projection-trace-le, rellich-inner-link, sq-integral-le-of-sq-le, stressnormsq-nonneg]
- sketch: Integrate projection_trace_le; ∫ tr(P Q) = ∫ |∇u|² x by rellich_inner_link; Cauchy–Schwarz with h = |S'| √(A − B x) against |S'|² and against |S'|²/|∇u|².
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### projection-scalar
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.projection_scalar
- prose: (E.A6) from the lower bounds for `Z` and `U` and the second row of (E.2), for every `j = k - 6 ≥ 0` (`main.tex` lines 1003–1019 and 2836–2841). Here `K = ((7T - p)/6)²`, `P = A_p - B_p C` and `R = A_p - B_p T`.
- status: proven · parents: [projection-inequality]
- children: [pos-right-of-mul-pos]
- sketch: With z = K E/P and v = K/R one has z ≥ 3 v; if z ≥ 3/10 the terms with j have the right sign, otherwise .794 z + 3.08 v < 1 directly.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sq-linkenergy-le
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.sq_linkEnergy_le
- prose: `E² ≤ ∫ |∇u|⁴`.
- status: proven · parents: [projection-inequality, energy-mean-le, sum-weight-conformalmass-le]
- children: [continuouson-gradnormsq, continuous-sphere-of-continuouson, integrable-sphere-of-continuous, isprobability-spheremeasure, sq-integral-le-of-sq-le]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### stressnormsq-nonneg
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.stressNormSq_nonneg
- prose: `|S'|² ≥ 0`.
- status: proven · parents: [projection-inequality, projection-mass-bounds, energy-mean-le, energy-variance-le, harmonic-energy-le-stressmass, sum-weight-conformalmass-le]
- children: [exists-singular-values, sum-sub-mean-le]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### pos-right-of-mul-pos
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.pos_right_of_mul_pos
- prose: `0 < b` if `0 < a b` and `0 ≤ a`.
- status: proven · parents: [axis-scalar, projection-scalar]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### gradnormsq-homext-inner
- decl: HarmonicMap/Link/SingularValues.lean:HarmonicMap.gradNormSq_homExt_inner
- prose: `|d(u · b)|² = ∑_i (∂_i u · b)²`.
- status: proven · parents: [gradnormsq-homext-inner-le, projection-trace-le]
- children: [fderiv-homext-inner, sum-sq-inner-apply-orthonormalbasis]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### continuous-stressnormsq
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.continuous_stressNormSq
- prose: `|S'|²` is continuous on the sphere.
- status: proven · parents: [projection-mass-bounds]
- children: [continuouson-gradnormsq, continuouson-gramnormsq, continuous-sphere-of-continuouson]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### continuous-sum-sq-inner
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.continuous_sum_sq_inner
- prose: `x = ∑_a (u · b_a)²` is continuous on the sphere.
- status: proven · parents: [projection-mass-bounds]
- children: [continuous-inner-const]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### projection-trace-le
- decl: HarmonicMap/SixSphere/ProjectionTrace.lean:HarmonicMap.projection_trace_le
- prose: The trace bound for a target projection of rank `p = 1, 2` (`main.tex` lines 985–1001): `tr(P_p Q) - |∇u|² (p - x)/6 ≤ |S'| √(A_p - B_p x)`, `x = |P_p u|²`, `A_p = p - p²/6`, `B_p = (7 - 2p)/6`. The trace is `∑_a |d(u · b_a)|²` for an orthonormal basis `b_a` of the range.
- status: proven · parents: [projection-mass-bounds]
- children: [exists-singular-values, gradnormsq-homext-inner, sum-mul-weight-sub-le, sum-sq-inner-div-normsq-le]
- sketch: In the basis of exists_singular_values: m_i = |P Z_i|²/|Z_i|² lies in [0, 1], and ∑ m_i ≤ p − x by Bessel for the orthogonal family Z_i ⊥ u; then sum_mul_weight_sub_le.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### exists-singular-values
- decl: HarmonicMap/Link/SingularValues.lean:HarmonicMap.exists_singular_values
- prose: The values of `du` on an orthonormal basis of the tangent space that diagonalizes `Fᵗ F`.
- status: proven · parents: [stressnormsq-nonneg, projection-trace-le]
- children: [exists-orthonormalbasis-diagonal, fderiv-homext-radial-zero, gradnormsq-homext-eq-sum-conformalfield, inner-conformalfield-eq-zero, sum-normsq-apply-orthonormalbasis, sum-sq-inner-apply-orthonormalbasis]
- sketch: exists_orthonormalBasis_diagonal for du at the point; sums of squares do not depend on the orthonormal basis; du(ξ) = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-sub-mean-le
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.sum_sub_mean_le
- prose: For `s ⊆ {1, …, 6}` the sum of `l_i - (mean)` over `s` is bounded by the trace-free norm.
- status: proven · parents: [stressnormsq-nonneg, sum-mul-weight-sub-le]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-mul-weight-sub-le
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.sum_mul_weight_sub_le
- prose: The aligned eigenvalues (`main.tex` lines 985–1001) for ranks `p = 1, 2`: six numbers `l_i ≥ 0` and weights `0 ≤ m_i ≤ 1` with `∑ m_i ≤ p - x`.
- status: proven · parents: [projection-trace-le]
- children: [sqrt-convex-combination-le, sum-sub-mean-le]
- sketch: Bound the sum by the largest and the two largest numbers, sum_sub_mean_le for each, and concavity of the square root.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sqrt-convex-combination-le
- decl: HarmonicMap/SixSphere/ProjectionScalar.lean:HarmonicMap.sqrt_convex_combination_le
- prose: `(1 - x) √a + x √b ≤ √((1 - x) a + x b)`: the square root is concave.
- status: proven · parents: [sum-mul-weight-sub-le]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

# Headline 7 — the initial bounds, main.tex II.1 (part of `pr:high`)

**Goal:** the II.1 chapter lemma as stated in PART2_PLAN.md, following main.tex lines 885–1208: for `k ≥ 7` a nonconstant stable link `u : S⁶ → S^k` is an
isometric embedding, or (E.1) holds in a singular frame of the first harmonic.

**Headline:** `decl: HarmonicMap/SixSphere/InitialBounds.lean:HarmonicMap.isometry_or_initialBounds` (statement unchanged). **Written and proved:** 2026-12-23,
branch `n7-high`, same pin and conventions.

**Complete:** all 98 nodes are proved; every declaration of this tree has the axioms `propext`, `Classical.choice`, `Quot.sound` only. No open leaf was ever
committed: the lemmas were proved in scratch and installed in the commits `b7e310e` and `40fe05f`. Independent derivation: run `wf_60b87af9-096` (statement true
as given, no extra hypothesis, no error found in the text; two proof tasks of the same run were finished by hand, see BLUEPRINT_PROGRESS.md). Review of the installed
proof and comparison with the paper: run `wf_d859a5da-57c`, 18 verdicts, 0 BLOCKING, one ADVISORY (the list of differences from the paper, all harmless).

Decisions (internal; no statement of the paper is changed):
* (E.4) with two degrees. The stress is tested with the Hessians of Π₂|∇u|² and Π₃|∇u|² only. From degree four on the variance term of (E.2) alone has weight
  (21 + 11 j)/81 · 30 ≥ (504 + 144 j)/81 = 8 (7/9 + 2 j/9), the weight of degree two. The Hessian estimate itself (`sq_integral_energy_laplacian_le`) is general.
* `∫ |∇u|² ξ = 0` comes from the same estimate: the trace-free Hessian of a linear function on the sphere is zero.
* Weights in place of the four-entry constraint and the majorization. For 0 ≤ w_i ≤ 1 with ∑ w_i = 3, ∑ w_i G_i is bounded directly by (E.3) and (E.4)
  (`sum_weight_conformalMass_le`). For each decreasing vector explicit weights give ∑ √(w_i l_i) ≥ √F₀ (`exists_slot_weights`); no convex hull of permutations, no
  infimum over denominators, and zero denominators need no limit.
* (E.7) alone excludes r ≥ 4/3 for k ≥ 8, and for k = 7 with μ ≤ 1/20; (E.5) is used only for k = 7 and μ ≥ 1/20. √F₀ is replaced by the line 4.1796 − .939 x,
  r = 4/3 + x. Smallest margins: .25 of 249 (second comparison) and .33 of 30 (first), both at r = 4/3, μ = 1/20.
* The scalars λ, d₀ and L_i are not optimized inside the integrals: both tests are proved for free scalars, and the optima are two discriminants.

The node list is generated from the compiled proofs (`.blueprint/edgesInitial.lean`, `.blueprint/mkTree2.awk`, `.blueprint/initialSketch.tsv`).

### isometry-or-initialbounds
- decl: HarmonicMap/SixSphere/InitialBounds.lean:HarmonicMap.isometry_or_initialBounds
- prose: Chapter II.1. Let `k ≥ 7` and let `u : S⁶ → S^k` be a nonconstant stable link. Either `u = A ξ` is an isometric embedding, or there is a singular frame for which the bounds (E.1) hold; in particular `t = E - 6 > 0`.
- status: proven · parents: []
- children: [defect-pos, energy-eq-of-le-six, energy-mean-le, energy-splitting, eq-affine-of-energy-le, exists-matched-frames, initial-final, integral-normsq-clm, isprobability-spheremeasure, mean-scalar, normalized-energy-lt, orthogonal-of-affine, projection-bounds]
- sketch: defect_pos and energy_splitting give c > 0 and E ≥ 6 c. If E ≤ 6, energy_mean_le and energy_eq_of_le_six give E = 6 c, so u is affine and orthogonal_of_affine applies. If E > 6, mean_scalar gives μ ≤ .073 r and B/t < .13, normalized_energy_lt gives r < 4/3, projection_bounds the two prefixes, and initial_final the rest.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### energy-eq-of-le-six
- decl: HarmonicMap/SixSphere/InitialFinal.lean:HarmonicMap.energy_eq_of_le_six
- prose: For `E ≤ 6` the mean bound forces `E = 6 (1 - B)` (`main.tex` lines 972–975).
- status: proven · parents: [isometry-or-initialbounds]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### energy-mean-le
- decl: HarmonicMap/SixSphere/MeanEnergy.lean:HarmonicMap.energy_mean_le
- prose: (E.4), second inequality, with the denominator of `a_E` cleared (`main.tex` lines 958–972). For `j = k - 6` it is `E B ≤ a_E (E - 6 + 6 B)`.
- status: proven · parents: [isometry-or-initialbounds]
- children: [continuous-sphere-restrict, energy-variance-le, integral-component-eq, integral-gradinner-link, residual-le-total, sphereaverage-inner, sq-linkenergy-le, stressnormsq-nonneg, weighted-pairing-nonneg]
- sketch: weighted_pairing_nonneg for φ = u · ū (∫ |∇u|² φ = 0 by harmonicity) for all s, energy_variance_le and residual_le_total; the discriminant in s gives (E B)² w ≤ E (K − P E) B (E − 6 c).
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### energy-splitting
- decl: HarmonicMap/SixSphere/InitialBounds.lean:HarmonicMap.energy_splitting
- prose: The energy, the mean and the first harmonic: `6 c ≤ E`, `8 (c - s) ≤ E - 6 c` and `s ≤ c` for `c = 1 - |ū|²`.
- status: proven · parents: [isometry-or-initialbounds, normalized-energy-lt]
- children: [energy-defect-ge, isprobability-spheremeasure, sphere-pythagoras]
- sketch: energy_defect_ge and sphere_pythagoras with |u| = 1.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### exists-matched-frames
- decl: HarmonicMap/LinearAlgebra/RectangularFrames.lean:HarmonicMap.exists_matched_frames
- prose: Orthonormal bases that diagonalize a linear map into a space of larger dimension, with the squares `l` of the singular values in decreasing order.
- status: proven · parents: [isometry-or-initialbounds]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### initial-final
- decl: HarmonicMap/SixSphere/InitialFinal.lean:HarmonicMap.initial_final
- prose: The remaining bounds of (E.1), from `r < 4/3` (`main.tex` lines 1202–1205).
- status: proven · parents: [isometry-or-initialbounds]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### mean-scalar
- decl: HarmonicMap/SixSphere/InitialFinal.lean:HarmonicMap.mean_scalar
- prose: `μ = B / c ≤ .073 r` and `B / t < .13`, from (E.4) with `a_6 < .4358` (`main.tex` lines 972–979).
- status: proven · parents: [isometry-or-initialbounds]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### normalized-energy-lt
- decl: HarmonicMap/SixSphere/InitialBounds.lean:HarmonicMap.normalized_energy_lt
- prose: `r < 4/3` (`main.tex` lines 1026–1200): the two matched tests exclude `E ≥ (22/3) c`.
- status: proven · parents: [isometry-or-initialbounds]
- children: [energy-splitting, exclusion-of-unnormalized, first-test-scalar, height-nonneg, projection-bounds, residualexcess-nonneg, residualmass-nonneg, second-test-scalar, sum-height-eq, sum-weight-conformalmass-le]
- sketch: In the frame of exists_matched_frames: first_test_scalar with z = B + .055 E, second_test_scalar, height_nonneg with sum_height_eq, sum_weight_conformalMass_le and Bessel for the mean, inserted in exclusion_of_unnormalized.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### energy-variance-le
- decl: HarmonicMap/SixSphere/MeanEnergy.lean:HarmonicMap.energy_variance_le
- prose: The first row of the strain inequality for `V = ∫ |∇u|⁴ - E²` and `Z`.
- status: proven · parents: [energy-mean-le, sum-weight-conformalmass-le]
- children: [strain-inequality, stressnormsq-nonneg]
- sketch: The first row of strain_inequality with U ≥ 0 dropped.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-component-eq
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.integral_component_eq
- prose: `∫ (u · b)²` and the energy of `u · b`, by the mean, the first harmonic and the residual.
- status: proven · parents: [energy-mean-le, matched-trace-le, tsum-degree-mul-le]
- children: [firstharmonic-inner, integral-gradnormsq-mul-inner-sq, integral-inner-clm-sq, rellich-inner-link, sphereaverage-inner, sphere-pythagoras]
- sketch: sphere_pythagoras and integral_gradNormSq_mul_inner_sq for the component u · b.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### residual-le-total
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.residual_le_total
- prose: `8 R(b) + X(b) ≤ |b|² (E - 6 (1 - |ū|²))`: each target direction carries at most the total (`main.tex` line 975).
- status: proven · parents: [energy-mean-le]
- children: [integral-gradnormsq-mul-inner-sq, isprobability-spheremeasure, residualexcess-nonneg, residualmass-nonneg, residual-smul, sphere-pythagoras, sum-residualexcess, sum-residualmass]
- sketch: In an orthonormal basis that contains b/|b| all terms 8 R + X are nonnegative and their sum is E − 6 (1 − |ū|²).
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### weighted-pairing-nonneg
- decl: HarmonicMap/SixSphere/MeanEnergy.lean:HarmonicMap.weighted_pairing_nonneg
- prose: The weighted pairing of `|∇u|²` with a function `φ` that satisfies `∫ |∇u|² φ = 0`, for every real `s` (`main.tex` lines 965–970).
- status: proven · parents: [energy-mean-le]
- children: [contdiffon-homext-gradnormsq, exists-harmonicproj-zero, harmoniccomponentsq-eq-normsq, harmoniccomponentsq-one-eq-zero, harmoniccomponentsq-zero, harmonic-energy-le-stressmass, hassum-degree-tail, hassum-inner-harmonicproj, integral-gradnormsq-mul-inner-eq-zero, weighted-pair-nonneg]
- sketch: Sum over the degrees j ≥ 2 of s² ω_j |Π_j e|² + 2 s ⟨Π_j e, Π_j φ⟩ + (λ_j − 6)/w |Π_j φ|² ≥ 0 (weighted_pair_nonneg), with ω_j (λ_j − 6) ≥ w; ω_2, ω_3 use harmonic_energy_le_stressMass, ω_j for j ≥ 4 only the variance.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### exclusion-of-unnormalized
- decl: HarmonicMap/SixSphere/InitialScalar.lean:HarmonicMap.exclusion_of_unnormalized
- prose: The exclusion of `E ≥ (22/3) c`, `c = 1 - B`, before the division by `c`.
- status: proven · parents: [normalized-energy-lt]
- children: [initial-exclusion]
- sketch: Divide by c; c (1 + μ) = 1.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### first-test-scalar
- decl: HarmonicMap/SixSphere/MatchedScalars.lean:HarmonicMap.first_test_scalar
- prose: (E.5), not divided by `c`, for any bound `z ≥ 0` with `∫ (u · ū)² ≤ |ū|² z`; and `l_i = 0` when `G_i = 0` (`main.tex` lines 1036–1055).
- status: proven · parents: [normalized-energy-lt]
- children: [first-test-nonneg]
- sketch: first_test_nonneg with β_i = 6/(7 G_i) and λ = k/(1 + (k − 1) z); for G_i = 0 a large β_i forces l_i = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### height-nonneg
- decl: HarmonicMap/SixSphere/MatchedScalars.lean:HarmonicMap.height_nonneg
- prose: The height inequality `C_i ≥ 0` for a unit target vector `b`, not divided by `c = 1 - |ū|²` (`main.tex` lines 1178–1184).
- status: proven · parents: [normalized-energy-lt]
- children: [integral-gradnormsq-mul-inner-sq, integral-inner-sub-average-sq, linktestfield-islinkvariation, shiftedjacobiform-linktestfield-le]
- sketch: shiftedJacobiForm_linkTestField_le with integral_gradNormSq_mul_inner_sq and integral_inner_sub_average_sq.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### second-test-scalar
- decl: HarmonicMap/SixSphere/MatchedScalars.lean:HarmonicMap.second_test_scalar
- prose: (E.7) before the enlargement of the denominators, not divided by `c`: with `S = ∑ l_i / M_i` and `g = k h - (k - 2) E - k² h |ū|² / (1 + 25 (k - 1) / 21)`.
- status: proven · parents: [normalized-energy-lt]
- children: [residualexcess-nonneg, residualmass-nonneg, second-test-nonneg]
- sketch: second_test_nonneg with β_i = 1/M_i, λ = δ k/(1 + 25 (k − 1)/21) and every δ; the discriminant in δ.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-height-eq
- decl: HarmonicMap/SixSphere/MatchedScalars.lean:HarmonicMap.sum_height_eq
- prose: The sum of the heights over an orthonormal basis of the target (`main.tex` line 1181).
- status: proven · parents: [normalized-energy-lt]
- children: [isprobability-spheremeasure, sphere-pythagoras, sum-normsq-adjoint-eq-sphere-integral, sum-residualexcess, sum-residualmass]
- sketch: sum_residualMass, sum_residualExcess, sphere_pythagoras and ∑ |Aᵗ b_i|² = 7 s.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-weight-conformalmass-le
- decl: HarmonicMap/SixSphere/ConformalMass.lean:HarmonicMap.sum_weight_conformalMass_le
- prose: The constraint on the masses `G_i = ∫ |Z_{e_i}|²`, in place of the paper's bound for four entries (`main.tex` lines 1064–1071): for weights `0 ≤ w_i ≤ 1` of sum `3`, `∑ w_i G_i` differs from `3 E / 7` by at most `(5/2) √(8/147) ‖Π₂ |∇u|²‖`.
- status: proven · parents: [normalized-energy-lt]
- children: [conformalfield-stress, continuouson-gradnormsq, continuous-sphere-of-continuouson, energy-variance-le, exists-weighted-quadratic, integrable-sphere-of-continuous, isprobability-spheremeasure, sq-harmonic-pairing-le, sq-integral-le-of-sq-le, sq-linkenergy-le, stressnormsq-nonneg, weighted-quadratic-moments]
- sketch: ∑ w_i G_i = 3E/7 − (5/2) x with x = ∫ e P_w (conformalField_stress); x² ≤ V N and x² ≤ (30/7) Z N with N = ∫ P_w² ≤ 8/147; energy_variance_le.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### residual-smul
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.residual_smul
- prose: Scaling of the residual quantities.
- status: proven · parents: [residual-le-total, matched-trace-le]
- children: [integral-gradnormsq-mul-inner-sq]
- sketch: The mass is quadratic in b; the excess by integral_gradNormSq_mul_inner_sq.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### contdiffon-homext-gradnormsq
- decl: HarmonicMap/SixSphere/MeanEnergy.lean:HarmonicMap.contDiffOn_homExt_gradNormSq
- prose: `|∇u|²` is smooth on the sphere.
- status: proven · parents: [weighted-pairing-nonneg, harmonic-energy-le-stressmass]
- children: [contdiffon-gradnormsq, contdiffon-homext-of-contdiffon]
- sketch: contDiffOn_gradNormSq off the origin.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### exists-harmonicproj-zero
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.exists_harmonicProj_zero
- prose: `Π₀ g` is the mean of `g` times a unit element.
- status: proven · parents: [weighted-pairing-nonneg, harmoniccomponentsq-zero]
- children: [evalpoly-homogeneous-zero-const, exists-harmonicpoly-of-mem, exists-mem-of-harmonicpoly, harmonicproj-mem, inner-eq-integral-of-aeeq, inner-harmonicproj-eq-integral, isprobability-spheremeasure, memlp-sphere-of-continuouson]
- sketch: H₀ is spanned by the class φ of the constant 1, |φ| = 1, and ⟨φ, Π₀ g⟩ = ∫ g.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### harmoniccomponentsq-zero
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.harmonicComponentSq_zero
- prose: `‖Π₀ g‖² = (∫ g)²`.
- status: proven · parents: [weighted-pairing-nonneg, harmoniccomponentsq-inner]
- children: [exists-harmonicproj-zero, harmoniccomponentsq-eq-normsq]
- sketch: exists_harmonicProj_zero: Π₀ g is the mean of g times a unit element.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### harmonic-energy-le-stressmass
- decl: HarmonicMap/SixSphere/MeanEnergy.lean:HarmonicMap.harmonic_energy_le_stressMass
- prose: The degrees two and three of `|∇u|²` are controlled by the stress (`main.tex` lines 951–957).
- status: proven · parents: [weighted-pairing-nonneg]
- children: [contdiffon-homext-gradnormsq, exists-harmonicpoly-of-mem, harmoniccomponentsq-eq-normsq, harmoniccomponentsq-nonneg, harmonicproj-mem, inner-eq-integral-of-aeeq, inner-harmonicproj-eq-integral, memlp-sphere-of-continuouson, sq-harmonic-pairing-le, stressnormsq-nonneg]
- sketch: sq_harmonic_pairing_le for P_2/8 + P_3/18, where P_i represents Π_i |∇u|²: Y² ≤ (15/2) Z Y for Y = (7/4) c_2 + (4/3) c_3.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### hassum-degree-tail
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.hasSum_degree_tail
- prose: The masses and the energies of degree at least two.
- status: proven · parents: [weighted-pairing-nonneg, tsum-degree-mul-le]
- children: [sphere-dirichlet-parseval, sphere-l2-parseval]
- sketch: sphere_l2_parseval and sphere_dirichlet_parseval without the first two terms.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### hassum-inner-harmonicproj
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.hasSum_inner_harmonicProj
- prose: Parseval for two smooth functions, by degrees.
- status: proven · parents: [weighted-pairing-nonneg]
- children: [harmonicproj-of-ae-eq, hassum-inner-starprojection, inner-eq-integral-of-aeeq, memlp-sphere-of-continuouson, spherical-harmonic-finitedimensional]
- sketch: hasSum_inner_starProjection for the classes of f and g.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-gradnormsq-mul-inner-eq-zero
- decl: HarmonicMap/SixSphere/MeanEnergy.lean:HarmonicMap.integral_gradNormSq_mul_inner_eq_zero
- prose: (E.3), first part: `∫ |∇u|² ξ = 0`. The trace-free Hessian of a linear function vanishes.
- status: proven · parents: [weighted-pairing-nonneg]
- children: [contdiffon-homext-of-contdiffon, gradinner-self, laplacian-homext-linear, sphere-green-identity, sq-integral-energy-laplacian-le]
- sketch: sq_integral_energy_laplacian_le for ψ = ⟨ξ, a⟩: Δψ = −6 ψ, so the right side is zero.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### weighted-pair-nonneg
- decl: HarmonicMap/SixSphere/MeanEnergy.lean:HarmonicMap.weighted_pair_nonneg
- prose: One degree of the weighted Cauchy inequality.
- status: proven · parents: [weighted-pairing-nonneg]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### initial-exclusion
- decl: HarmonicMap/SixSphere/InitialScalar.lean:HarmonicMap.initial_exclusion
- prose: The numerical exclusion of `r ≥ 4/3` (`main.tex` lines 1064–1200) in variables divided by `c`: `h7` is (E.7) before the enlargement of the denominators, and `h5` is (E.5), needed for `k = 7` only.
- status: proven · parents: [exclusion-of-unnormalized]
- children: [exists-scaled-weights, first-comparison-false, second-comparison-ge-eight, second-comparison-seven, second-comparison-upper, weighted-mass-ge-eight, weighted-mass-seven, weighted-mass-seven']
- sketch: γ ≥ 0 gives k ≤ 13 and r ≤ 11/4. exists_scaled_weights; for k = 7 the first comparison if μ ≥ 1/20 and the second one if μ ≤ 1/20; for k ≥ 8 the second one.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### first-test-nonneg
- decl: HarmonicMap/SixSphere/MatchedTest.lean:HarmonicMap.first_test_nonneg
- prose: The first test, `P - λ Y_ū - C_L` with `L e_i = β_i A e_i`; it gives (E.5) after the choice of `λ` and `β`. Here `l_i = |A e_i|²` and `G_i = ∫ |Z_{e_i}|²`.
- status: proven · parents: [first-test-scalar]
- children: [exists-scaled-firstharmonic, reducedbilin-add-smul-left, reducedbilin-average, reducedbilin-comm, reducedbilin-matched, reducedtrace-add-smul, reducedtrace-nonneg, reducedtrace-self]
- sketch: reducedTrace_nonneg for P − λ Y_ū − C_L, expanded by reducedTrace_add_smul with reducedTrace_self, reducedBilin_average and reducedBilin_matched.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### second-test-nonneg
- decl: HarmonicMap/SixSphere/SecondMatchedTest.lean:HarmonicMap.second_test_nonneg
- prose: The second test, `Y_{Lξ} + (2/3) C_L - δ P + λ Y_ū`, after the square in `p_L` is completed; it gives (E.7) after the choice of `δ`, `λ` and `β` (`main.tex` lines 1131–1172).
- status: proven · parents: [second-test-scalar]
- children: [arrayforms-six, contdiffon-homext-clm, exists-scaled-firstharmonic, matched-trace-le, reducedbilin-add-smul-left, reducedbilin-average, reducedbilin-comm, reducedbilin-matched, reducedtrace-add-smul, reducedtrace-nonneg, reducedtrace-self, sq-integral-mean-linear-le]
- sketch: reducedTrace_nonneg for Y_{Lξ} + (2/3) C_L − δ P + λ Y_ū, matched_trace_le, and the square in p_L completed with sq_integral_mean_linear_le.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### exists-weighted-quadratic
- decl: HarmonicMap/SixSphere/ConformalMass.lean:HarmonicMap.exists_weighted_quadratic
- prose: The quadratic harmonic `∑ w_i ⟨x, e_i⟩² - (3/7) |x|²` for weights of sum `3`.
- status: proven · parents: [sum-weight-conformalmass-le]
- children: [pderiv-pderiv-c-mul-sq]
- sketch: The polynomial ∑ w_i l_i² − (3/7) ∑ X_a² with l_i the linear form of e_i; its Laplacian is 2 · 3 − 14 · 3/7 = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sq-harmonic-pairing-le
- decl: HarmonicMap/SixSphere/MeanEnergy.lean:HarmonicMap.sq_harmonic_pairing_le
- prose: The Hessian pairing for a combination of harmonic polynomials of degrees two and three: with `N_i = ∫ P_i²` and `x_i = ∫ |∇u|² P_i`, tested on `a P₂ + b P₃`.
- status: proven · parents: [sum-weight-conformalmass-le, harmonic-energy-le-stressmass]
- children: [contdiffon-homext-evalpoly, continuouson-gradnormsq, continuous-sphere-of-continuouson, continuous-sphere-restrict, gradinner-self, harmonicpoly-integral-orthogonal, integrable-sphere-of-continuous, laplacian-homext-harmonic-poly, sphere-green-identity, sq-integral-energy-laplacian-le]
- sketch: sq_integral_energy_laplacian_le for ψ = a P + b Q with ΔP = −14 P, ΔQ = −24 Q on the sphere and ∫ P Q = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### weighted-quadratic-moments
- decl: HarmonicMap/SixSphere/ConformalMass.lean:HarmonicMap.weighted_quadratic_moments
- prose: `∫ P² ≤ 8/147` for weights between `0` and `1` of sum `3` (`main.tex` lines 1068–1070).
- status: proven · parents: [sum-weight-conformalmass-le]
- children: [integrable-sphere-of-continuous, isprobability-spheremeasure, sphere-inner-moment, sphere-inner-sq-mul-inner-sq]
- sketch: The moments ∫ ⟨ξ, e_i⟩² ⟨ξ, e_j⟩² = (1 + 2 δ_ij)/63 and ∑ w_i² ≤ ∑ w_i = 3.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sq-integral-energy-laplacian-le
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.sq_integral_energy_laplacian_le
- prose: The stress against trace-free Hessians (`main.tex` lines 949–957). For a harmonic map `u` and a function `ψ` on `S⁶`, `(∫ |∇u|² Δψ)² ≤ (15/2) Z (∫ (Δψ)² - 6 ∫ |∇ψ|²)`, `Z = ∫ |S'|²`.
- status: proven · parents: [integral-gradnormsq-mul-inner-eq-zero, sq-harmonic-pairing-le]
- children: [contdiffon-conformalfield, contdiffon-laplacian, continuouson-fderiv-fderiv-apply, continuouson-gradnormsq, continuouson-gramnormsq, integrable-sphere-of-continuouson-density, integral-gram-hessian-eq, integral-sum-sq-tangentialhessian, sq-gram-hessian-le, sq-integral-le-of-sq-le]
- sketch: sq_gram_hessian_le integrated with sq_integral_le_of_sq_le; integral_gram_hessian_eq gives ∫ (⟨FᵗF, ∇²ψ⟩ − e Δψ/6) = (1/3) ∫ e Δψ, integral_sum_sq_tangentialHessian the other factor (5/6)(∫ (Δψ)² − 6 ∫ |∇ψ|²).
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### exists-scaled-weights
- decl: HarmonicMap/SixSphere/InitialScalar.lean:HarmonicMap.exists_scaled_weights
- prose: Reduction of the total to `t₀ = 7 - 7 r / 8` by a factor `τ ≤ 1`, and weights for the reduced vector (`main.tex` lines 1080–1106).
- status: proven · parents: [initial-exclusion]
- children: [exists-slot-weights, root-sum-ge]
- sketch: Scale to the sum 7 − 7r/8; exists_slot_weights with root_sum_ge.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### first-comparison-false
- decl: HarmonicMap/SixSphere/InitialScalar.lean:HarmonicMap.first_comparison_false
- prose: (E.5) is impossible for `k = 7`, `μ = 1/20 + y ≥ 1/20` (`main.tex` lines 1064–1130).
- status: proven · parents: [initial-exclusion]
- children: [first-comparison-seven, sq-sum-sqrt-le]
- sketch: sq_sum_sqrt_le with D = G and first_comparison_seven.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### second-comparison-ge-eight
- decl: HarmonicMap/SixSphere/InitialComparison.lean:HarmonicMap.second_comparison_ge_eight
- prose: The second comparison for `8 ≤ k ≤ 13` (`main.tex` lines 1185–1200).
- status: proven · parents: [initial-exclusion]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### second-comparison-seven
- decl: HarmonicMap/SixSphere/InitialComparison.lean:HarmonicMap.second_comparison_seven
- prose: The second comparison for `k = 7` and `μ ≤ 1/20` (`main.tex` lines 1185–1200).
- status: proven · parents: [initial-exclusion]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### second-comparison-upper
- decl: HarmonicMap/SixSphere/InitialScalar.lean:HarmonicMap.second_comparison_upper
- prose: (E.7) with the enlarged denominators and the weights (`main.tex` lines 1173–1191), for the scaled vector `τ σ` of sum `t` and a lower bound `L` of `∑ √(w_i τ σ_i)`.
- status: proven · parents: [initial-exclusion]
- children: [sq-sum-sqrt-le, sum-weight-le, sum-weight-split]
- sketch: M_i ≤ α + η σ_i + H_i since 3 κ ≥ .1 (2 + j); x/(α + η x + H) increases in x; sq_sum_sqrt_le and the sum of w_i D_i.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### weighted-mass-ge-eight
- decl: HarmonicMap/SixSphere/InitialComparison.lean:HarmonicMap.weighted_mass_ge_eight
- prose: The bound for `∑ w_i G_i`, `k ≥ 8`.
- status: proven · parents: [initial-exclusion]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### weighted-mass-seven
- decl: HarmonicMap/SixSphere/InitialComparison.lean:HarmonicMap.weighted_mass_seven
- prose: The bound for `∑ w_i G_i` in the second comparison, `k = 7`.
- status: proven · parents: [initial-exclusion]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### weighted-mass-seven'
- decl: HarmonicMap/SixSphere/InitialComparison.lean:HarmonicMap.weighted_mass_seven'
- prose: The bound for `∑ w_i G_i` in the first comparison, `k = 7`.
- status: proven · parents: [initial-exclusion]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### exists-scaled-firstharmonic
- decl: HarmonicMap/SixSphere/MatchedTest.lean:HarmonicMap.exists_scaled_firstHarmonic
- prose: The matrix `L e_i = β_i A e_i`.
- status: proven · parents: [first-test-nonneg, second-test-nonneg]
- children: [sourcediag-apply-basis]
- sketch: L = A ∘ sourceDiag e β.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-average
- decl: HarmonicMap/SixSphere/MatchedTest.lean:HarmonicMap.reducedBilin_average
- prose: The forms of `Y_ū` with an array `Y_g + C_M` (`main.tex` lines 1037–1039).
- status: proven · parents: [first-test-nonneg, second-test-nonneg]
- children: [contdiffon-homext-clm, continuous-sphere-restrict, integrable-sphere-of-continuous, isprobability-spheremeasure, reducedbilin-const, reducedbilin-diag, sphereaverage-inner, sphere-inner-mean-zero]
- sketch: reducedBilin_const; ∫ u · ū = |ū|² and ∫ ū · Lξ = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedbilin-matched
- decl: HarmonicMap/SixSphere/MatchedTest.lean:HarmonicMap.reducedBilin_matched
- prose: The forms that contain `C_L` (`main.tex` lines 1032–1034 and 1131).
- status: proven · parents: [first-test-nonneg, second-test-nonneg, matched-trace-le]
- children: [contdiffon-homext-clm, integral-currentpairing-const, integral-currentpairing-self, reducedbilin-conformal, reducedbilin-diag]
- sketch: reducedBilin_conformal with integral_currentPairing_self and integral_currentPairing_const.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### reducedtrace-nonneg
- decl: HarmonicMap/SixSphere/MatchedTest.lean:HarmonicMap.reducedTrace_nonneg
- prose: Stability on the columns of `Y_f + C_L`.
- status: proven · parents: [first-test-nonneg, second-test-nonneg]
- children: [arraycolumn-islinkvariation]
- sketch: Stability on each column (arrayColumn_isLinkVariation); for r = k no scalar form is subtracted.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### matched-trace-le
- decl: HarmonicMap/SixSphere/SecondMatchedTest.lean:HarmonicMap.matched_trace_le
- prose: The form on `Y_{Lξ} + (2/3) C_L`, for `A e_i = √l_i b_i` and `L e_i = β_i A e_i` (`main.tex` lines 1131–1151). The degrees at least two enter through the lower bound of the current by degrees.
- status: proven · parents: [second-test-nonneg]
- children: [arrayforms-six, continuous-sphere-restrict, integrable-sphere-of-continuous, integral-component-eq, integral-currentpairing-clm-bounds, reducedbilin-matched, residual-smul, summable-mul-harmoniccomponentsq, tsum-degree-mul-le]
- sketch: arrayForms_six for H(Y_{Lξ}), reducedBilin_matched for the terms with C_L, the lower bound in integral_currentPairing_clm_bounds, and tsum_degree_mul_le for the degrees at least two.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sq-integral-mean-linear-le
- decl: HarmonicMap/SixSphere/MatchedTest.lean:HarmonicMap.sq_integral_mean_linear_le
- prose: `|∫ (u · Lξ) (u · ū)|² ≤ (|ū|² - ∫ (u · ū)²) p_L` (`main.tex` lines 1152–1155).
- status: proven · parents: [second-test-nonneg]
- children: [continuous-sphere-restrict, integrable-sphere-of-continuous, isprobability-spheremeasure, sphere-inner-mean-zero, sq-integral-le-of-sq-le]
- sketch: ∫ (u · ū)(u · Lξ) = ∫ ((u · ū)(u · Lξ) − ū · Lξ) since ∫ Lξ = 0; the Gram inequality for the parts perpendicular to u.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### pderiv-pderiv-c-mul-sq
- decl: HarmonicMap/SixSphere/ConformalMass.lean:HarmonicMap.pderiv_pderiv_C_mul_sq
- prose: The second derivative of the square of a linear polynomial.
- status: proven · parents: [exists-weighted-quadratic]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### contdiffon-laplacian
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.contDiffOn_laplacian
- prose: The Laplacian of a smooth function is smooth.
- status: proven · parents: [sq-integral-energy-laplacian-le, integral-sum-sq-tangentialhessian, integral-gradient-laplacian, fderiv-homext-laplacian]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### continuouson-fderiv-fderiv-apply
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.continuousOn_fderiv_fderiv_apply
- prose: `∂²(homExt ψ)(v, w)` is continuous off the origin.
- status: proven · parents: [sq-integral-energy-laplacian-le, integral-gram-hessian-eq]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### integral-gram-hessian-eq
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.integral_gram_hessian_eq
- prose: The stress identity `∫ ⟨FᵗF, ∇²ψ⟩ = (1/2) ∫ |∇u|² Δψ` for a harmonic map `u`.
- status: proven · parents: [sq-integral-energy-laplacian-le]
- children: [contdiffon-conformalfield, contdiffon-gradnormsq, contdiffon-homext-of-contdiffon, continuouson-fderiv-fderiv-apply, continuouson-gradinner, gradinner-link-comp-gradient, inner-conformalfield-eq-zero, integrable-sphere-of-continuouson-density, integral-gradinner-link, sphere-green-identity]
- sketch: The first variation of u in the direction ∑ X_i Z_i is zero (integral_gradInner_link and u · Z_i = 0); gradInner_link_comp_gradient; Green for ∫ ⟨∇ψ, ∇e⟩.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-sum-sq-tangentialhessian
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.integral_sum_sq_tangentialHessian
- prose: The Bochner identity `∫ |∇²ψ|² = ∫ (Δψ)² - (d - 1) ∫ |∇ψ|²`.
- status: proven · parents: [sq-integral-energy-laplacian-le]
- children: [contdiffon-conformalfield, contdiffon-homext-of-contdiffon, contdiffon-laplacian, continuouson-gradnormsq, gradinner-self, integrable-sphere-of-continuouson-density, integral-gradient-laplacian, laplacian-homext-conformalfield-eq, sphere-green-identity, sum-sq-conformalfield, sum-sq-tangentialhessian-eq]
- sketch: sum_sq_tangentialHessian_eq, Green for each X_i with laplacian_homExt_conformalField_eq, and integral_gradient_laplacian.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sq-gram-hessian-le
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.sq_gram_hessian_le
- prose: The pointwise estimate `(⟨FᵗF, ∇²ψ⟩ - |∇u|² Δψ / 6)² ≤ |S'|² (|∇²ψ|² - (Δψ)² / 6)`.
- status: proven · parents: [sq-integral-energy-laplacian-le]
- children: [fderiv-homext-radial-zero, gradnormsq-homext-eq-sum-conformalfield, gram-tangential, laplacian-eq-sum-single, matrix-tangential-cauchy-schwarz, sq-trace-le-of-tangential, sum-coord-hessian, sum-coord-smul-conformalfield, sum-coord-sq]
- sketch: matrix_tangential_cauchy_schwarz for ⟨Z_a, Z_i⟩ and ∂_a ∂_i Ψ + ξ_a X_i + ξ_i X_a; both have rows perpendicular to ξ.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### exists-slot-weights
- decl: HarmonicMap/SixSphere/InitialSlots.lean:HarmonicMap.exists_slot_weights
- prose: The weights that replace the majorization (`main.tex` lines 1088–1096): for a decreasing `l ≥ 0` of sum `t` with `l_1 ≤ p` and `l_1 + l_2 ≤ q`, some weights `0 ≤ w_i ≤ 1` of sum `3` give `∑ √(w_i l_i) ≥ √p + √(q - p) + √(t - q)`.
- status: proven · parents: [exists-scaled-weights]
- children: [mul-sqrt-div, sqrt-div-mul-self, sum-three-sqrt-le]
- sketch: Three cases by l_1 ≤ t/3 and l_2 ≤ (t − l_1)/2; the weights are proportional to l_i outside the full entries, and sum_three_sqrt_le compares the three slots.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### root-sum-ge
- decl: HarmonicMap/SixSphere/InitialComparison.lean:HarmonicMap.root_sum_ge
- prose: The three roots of `F₀` (`main.tex` lines 1088–1106) for `r = 4/3 + x`, `0 ≤ x ≤ 17/12`, from below by one linear function, together with the order of the three slots.
- status: proven · parents: [exists-scaled-weights]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### first-comparison-seven
- decl: HarmonicMap/SixSphere/InitialComparison.lean:HarmonicMap.first_comparison_seven
- prose: The first comparison for `k = 7` and `μ ≥ 1/20` (`main.tex` lines 1064–1130), with the denominator cleared.
- status: proven · parents: [first-comparison-false]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sq-sum-sqrt-le
- decl: HarmonicMap/SixSphere/InitialScalar.lean:HarmonicMap.sq_sum_sqrt_le
- prose: The Cauchy step: `(∑ √(w_i s_i))² ≤ (∑ s_i / D_i) (∑ w_i D_i)`, where `s_i = 0` if `D_i = 0`.
- status: proven · parents: [first-comparison-false, second-comparison-upper]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-weight-le
- decl: HarmonicMap/SixSphere/InitialScalar.lean:HarmonicMap.sum_weight_le
- prose: `∑ w_i f_i ≤ ∑ f_i` for `0 ≤ f_i` and `w_i ≤ 1`.
- status: proven · parents: [second-comparison-upper]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-weight-split
- decl: HarmonicMap/SixSphere/InitialScalar.lean:HarmonicMap.sum_weight_split
- prose: Linearity of a weighted sum of five terms.
- status: proven · parents: [second-comparison-upper]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sourcediag-apply-basis
- decl: HarmonicMap/SixSphere/MatchedTest.lean:HarmonicMap.sourceDiag_apply_basis
- prose: The multiplier `e_i ↦ m_i e_i`.
- status: proven · parents: [exists-scaled-firstharmonic]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### arraycolumn-islinkvariation
- decl: HarmonicMap/SixSphere/MatchedTest.lean:HarmonicMap.arrayColumn_isLinkVariation
- prose: A column of `Y_f + C_L` is a variation of `u`.
- status: proven · parents: [reducedtrace-nonneg]
- children: [conformalfield-islinkvariation, contdiffon-homext-arraycolumn, rotation-islinkvariation]
- sketch: Sum of a rotation field and a conformal field.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### tsum-degree-mul-le
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.tsum_degree_mul_le
- prose: The degrees `j ≥ 2` of `u · b` on `S⁶`, weighted by `j`: since `j - 2 ≤ .1 (λ_j - 14)`, the sum is at most `2 R + .1 X` for the mass `R` and the excess `X` of the residual.
- status: proven · parents: [matched-trace-le]
- children: [harmoniccomponentsq-inner, harmoniccomponentsq-nonneg, hassum-degree-tail, integral-component-eq]
- sketch: j ≤ .6 + .1 λ_j for j ≥ 2, summed with hasSum_degree_tail and harmonicComponentSq_inner.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### gradinner-link-comp-gradient
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.gradInner_link_comp_gradient
- prose: The density of the first variation in the direction `∑ X_i Z_i = du(∇ψ)`.
- status: proven · parents: [integral-gram-hessian-eq]
- children: [contdiffon-conformalfield, contdiffon-homext-of-contdiffon, fderiv-homext-radial-zero, gradinner-homext-sum, gradinner-scalar-eq-sum, gradinner-smul-conformalfield, sum-coord-smul-conformalfield]
- sketch: Sum of gradInner_smul_conformalField over i.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### integral-gradient-laplacian
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.integral_gradient_laplacian
- prose: `⟨∇ψ, ∇(ΔΨ)⟩` integrates against the sphere to `-∫ (ΔΨ)²` (Green).
- status: proven · parents: [integral-sum-sq-tangentialhessian]
- children: [contdiffon-homext-of-contdiffon, contdiffon-laplacian, gradinner-homext-laplacian, sphere-green-identity]
- sketch: gradInner_homExt_laplacian and Green for ψ and Δψ.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### laplacian-homext-conformalfield-eq
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.laplacian_homExt_conformalField_eq
- prose: `Δ (homExt X_a) = ∂_a (Δ (homExt w)) + (d - 2) X_a` on the sphere for `X_a = ∂_a (homExt w)`.
- status: proven · parents: [integral-sum-sq-tangentialhessian]
- children: [contdiffon-conformalfield, fderiv-conformalfield-apply-self, gradient-comp-norm, homext-conformalfield, laplacian-fderiv-apply, laplacian-fun-smul, laplacian-norm]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-sq-conformalfield
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.sum_sq_conformalField
- prose: `∑_i X_i²` is `|∇ψ|²`.
- status: proven · parents: [integral-sum-sq-tangentialhessian]
- children: [gradnormsq-homext-eq-sum-conformalfield']
- sketch: |∇ψ|² in the coordinate vectors.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-sq-tangentialhessian-eq
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.sum_sq_tangentialHessian_eq
- prose: `|∇²ψ|² = ∑_i |∇ X_i|² - |∇ψ|²` for the intrinsic Hessian and `X_i = ∂_i Ψ`.
- status: proven · parents: [integral-sum-sq-tangentialhessian]
- children: [fderiv-homext-radial-zero, fderiv-homext-conformalfield', gradnormsq-homext-eq-sum-conformalfield', inner-single-coord, quad-identity, sum-coord-hessian-snd, sum-coord-smul-conformalfield, sum-coord-sq]
- sketch: quad_identity for D²Ψ and X, with ∑ ξ_i ∂_a ∂_i Ψ = −X_a and ∑ ξ_a X_a = 0.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### gram-tangential
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.gram_tangential
- prose: `∑_a ξ_a ⟨Z_a, Z_i⟩ = 0` (the Gram matrix is tangential in its first index).
- status: proven · parents: [sq-gram-hessian-le, gradinner-smul-conformalfield]
- children: [fderiv-homext-radial-zero, sum-coord-smul-conformalfield]
- sketch: ∑ ξ_a Z_a = 0, the radial derivative of a function of degree zero.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### laplacian-eq-sum-single
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.laplacian_eq_sum_single
- prose: The Laplacian in the coordinate vectors.
- status: proven · parents: [sq-gram-hessian-le]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### matrix-tangential-cauchy-schwarz
- decl: HarmonicMap/LinearAlgebra/TangentialMatrix.lean:HarmonicMap.matrix_tangential_cauchy_schwarz
- prose: Pointwise matrix Cauchy–Schwarz against the tangential projector `P = I - ξ ξᵀ`.
- status: proven · parents: [sq-gram-hessian-le]
- children: [double-cauchy-schwarz]
- sketch: Subtract the traces times I − ξ ξᵗ and use double_cauchy_schwarz.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sq-trace-le-of-tangential
- decl: HarmonicMap/LinearAlgebra/TangentialMatrix.lean:HarmonicMap.sq_trace_le_of_tangential
- prose: `(tr t)² ≤ (n - 1) |t|²` for a matrix whose columns are perpendicular to a unit vector.
- status: proven · parents: [sq-gram-hessian-le]
- children: [double-cauchy-schwarz]
- sketch: The trace is the pairing with I − ξ ξᵗ, whose squared norm is n − 1.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-coord-hessian
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.sum_coord_hessian
- prose: `∑_a ξ_a ∂_a ∂_v Ψ = -∂_v Ψ`.
- status: proven · parents: [sq-gram-hessian-le, sum-coord-hessian-snd]
- children: [hessian-apply-self, sum-single-eq]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-coord-smul-conformalfield
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.sum_coord_smul_conformalField
- prose: `∑ ξ_a ∂_a (homExt w)` is the radial derivative.
- status: proven · parents: [sq-gram-hessian-le, gradinner-link-comp-gradient, sum-sq-tangentialhessian-eq, gram-tangential, gradinner-homext-laplacian]
- children: [sum-single-eq]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-coord-sq
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.sum_coord_sq
- prose: `∑ ξ_a² = |ξ|²`.
- status: proven · parents: [sq-gram-hessian-le, sum-sq-tangentialhessian-eq]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### mul-sqrt-div
- decl: HarmonicMap/SixSphere/InitialSlots.lean:HarmonicMap.mul_sqrt_div
- prose: `D √(m / D) = m √(D / m)`.
- status: proven · parents: [exists-slot-weights]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sqrt-div-mul-self
- decl: HarmonicMap/SixSphere/InitialSlots.lean:HarmonicMap.sqrt_div_mul_self
- prose: `√((m x / D) x) = x √(m / D)`.
- status: proven · parents: [exists-slot-weights]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-three-sqrt-le
- decl: HarmonicMap/SixSphere/InitialSlots.lean:HarmonicMap.sum_three_sqrt_le
- prose: Three square roots under two prefix bounds: if `y₁ ≤ v₁`, `y₁ + y₂ ≤ v₁ + v₂` and the sums of three are equal, both decreasing, then `∑ √v_i ≤ ∑ √y_i`.
- status: proven · parents: [exists-slot-weights]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### harmoniccomponentsq-inner
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.harmonicComponentSq_inner
- prose: Degrees zero and one of `u · b`.
- status: proven · parents: [tsum-degree-mul-le]
- children: [continuous-sphere-restrict, harmoniccomponentsq-one, harmoniccomponentsq-zero, integrable-sphere-of-continuous, sphereaverage-inner, sphere-integral-inner-mul-inner]
- sketch: harmonicComponentSq_zero and harmonicComponentSq_one for u · b; ∫ (u · b) ξ = Aᵗ b/(d + 1).
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### gradinner-homext-sum
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.gradInner_homExt_sum
- prose: `gradInner` is additive in the second slot over a finite sum of fields.
- status: proven · parents: [gradinner-link-comp-gradient]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### gradinner-scalar-eq-sum
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.gradInner_scalar_eq_sum
- prose: A scalar `gradInner` written in the coordinate frame.
- status: proven · parents: [gradinner-link-comp-gradient]
- children: [sum-inner-apply-orthonormalbasis]
- sketch: The orthonormal basis in the definition replaced by the coordinate vectors.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### gradinner-smul-conformalfield
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.gradInner_smul_conformalField
- prose: The density of the first variation in the direction `X_i Z_i`.
- status: proven · parents: [gradinner-link-comp-gradient]
- children: [contdiffon-conformalfield, contdiffon-homext-of-contdiffon, fderiv-homext-conformalfield, fderiv-homext-conformalfield', fderiv-homext-smul-field, gram-tangential, homext-conformalfield-sphere, inner-single-coord, sum-inner-apply-orthonormalbasis, sum-inner-hessian]
- sketch: The product rule for X_i Z_i and fderiv_homExt_conformalField' for the derivative of X_i.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### gradinner-homext-laplacian
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.gradInner_homExt_laplacian
- prose: `⟨∇ψ, ∇(ΔΨ)⟩ = ∑_i X_i ∂_i(ΔΨ)` on the sphere.
- status: proven · parents: [integral-gradient-laplacian]
- children: [fderiv-homext-radial-zero, fderiv-homext-laplacian, inner-single-coord, sum-coord-smul-conformalfield, sum-inner-apply-orthonormalbasis]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### gradnormsq-homext-eq-sum-conformalfield'
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.gradNormSq_homExt_eq_sum_conformalField'
- prose: `|∇w|²` in the coordinate vectors, for any target space.
- status: proven · parents: [sum-sq-conformalfield, sum-sq-tangentialhessian-eq]
- children: [sum-normsq-apply-orthonormalbasis]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### fderiv-homext-conformalfield'
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.fderiv_homExt_conformalField'
- prose: The derivative of `homExt (∂_a (homExt w))` on the sphere, for any target space.
- status: proven · parents: [sum-sq-tangentialhessian-eq, gradinner-smul-conformalfield]
- children: [contdiffon-conformalfield, gradient-comp-norm, homext-conformalfield]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### inner-single-coord
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.inner_single_coord
- prose: The coordinates of `ξ` as inner products.
- status: proven · parents: [sum-sq-tangentialhessian-eq, gradinner-smul-conformalfield, gradinner-homext-laplacian, sum-inner-hessian]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### quad-identity
- decl: HarmonicMap/LinearAlgebra/TangentialMatrix.lean:HarmonicMap.quad_identity
- prose: Trace-free square expansion.
- status: proven · parents: [sum-sq-tangentialhessian-eq]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### sum-coord-hessian-snd
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.sum_coord_hessian_snd
- prose: `∑_i ξ_i ∂_a ∂_i Ψ = -∂_a Ψ`.
- status: proven · parents: [sum-sq-tangentialhessian-eq]
- children: [hessian-symm, sum-coord-hessian]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### double-cauchy-schwarz
- decl: HarmonicMap/LinearAlgebra/TangentialMatrix.lean:HarmonicMap.double_cauchy_schwarz
- prose: The Cauchy–Schwarz inequality for two matrices.
- status: proven · parents: [matrix-tangential-cauchy-schwarz, sq-trace-le-of-tangential]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### hessian-apply-self
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.hessian_apply_self
- prose: The second derivative in a radial direction, by homogeneity of the first one.
- status: proven · parents: [sum-coord-hessian]
- children: [fderiv-conformalfield-apply-self, fderiv-conformalfield-eq-snd]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-single-eq
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.sum_single_eq
- prose: `ξ = ∑ ξ_a e_a`.
- status: proven · parents: [sum-coord-hessian, sum-coord-smul-conformalfield]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### harmoniccomponentsq-one
- decl: HarmonicMap/Link/DegreeMass.lean:HarmonicMap.harmonicComponentSq_one
- prose: `‖Π₁ g‖² = (d + 1) |∫ g ξ|²`.
- status: proven · parents: [harmoniccomponentsq-inner]
- children: [memlp-sphere-of-continuouson, norm-sq-proj-one, norm-sq-proj-tolp, spherical-harmonic-finitedimensional]
- sketch: norm_sq_proj_one for the class of g.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### fderiv-homext-smul-field
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.fderiv_homExt_smul_field
- prose: The product rule for the extension of `φ Y`.
- status: proven · parents: [gradinner-smul-conformalfield]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### homext-conformalfield-sphere
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.homExt_conformalField_sphere
- prose: On the sphere the extension of `∂_a (homExt w)` has the same value.
- status: proven · parents: [gradinner-smul-conformalfield]
- children: [homext-conformalfield]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### sum-inner-hessian
- decl: HarmonicMap/Link/StressHessian.lean:HarmonicMap.sum_inner_hessian
- prose: `∑_a ⟨Z_a, D²U(e_a, e_i)⟩ = ½ ∂_i e - ξ_i e`.
- status: proven · parents: [gradinner-smul-conformalfield]
- children: [fderiv-homext-conformalfield, fderiv-homext-gradnormsq, gradnormsq-homext-eq-sum-conformalfield, inner-single-coord]
- sketch: Half the derivative of e = ∑ |Z_a|², with the symmetry of D²U.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### fderiv-homext-laplacian
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.fderiv_homExt_laplacian
- prose: The derivative of `homExt (ΔΨ)`, where `ΔΨ` is degree `-2` homogeneous.
- status: proven · parents: [gradinner-homext-laplacian]
- children: [contdiffon-laplacian, laplacian-homext-smul]
- sketch: direct from the children, see the compiled proof.
- audit: cv n/a · ds YES (compiled) · ac YES (2026-12-23 r1) · gc YES (compiled)

### hessian-symm
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.hessian_symm
- prose: Symmetry of the second derivative.
- status: proven · parents: [sum-coord-hessian-snd]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

### fderiv-conformalfield-eq-snd
- decl: HarmonicMap/Link/HomExtHessian.lean:HarmonicMap.fderiv_conformalField_eq_snd
- prose: The derivative of `∂_a (homExt w)` is a second derivative.
- status: proven · parents: [hessian-apply-self]
- audit: cv n/a · ds n/a · ac YES (2026-12-23 r1) · gc n/a

