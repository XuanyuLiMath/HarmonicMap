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
- status: pending · parents: [main-n4, main-n5]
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
- status: proven · parents: [link-of-homogeneous, eq-all-sum-identity] · audit: ac YES (2026-12-14 r1)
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
- status: proven · parents: [gradnormsq-septestfield, laplacian-homext-conformalfield] · audit: ac YES (2026-12-14 r1)

### fderiv-homext-radial-zero
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.fderiv_homExt_apply_self_eq_zero
- prose: D(homExt W)(x) x = 0 for x ≠ 0 (Euler in degree 0; Mathlib HasFDerivAt.apply_self_eq_smul_of_eventuallyEq).
- status: proven · parents: [gradnormsq-septestfield] · audit: ac YES (2026-12-14 r1)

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
- status: proven · parents: [link-classification-d3, link-classification-d4] · audit: ac YES (2026-12-14 r1)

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
- status: proven · parents: [link-classification-d3, energy-le-four-c-d4, link-classification-d4] · audit: ac YES (2026-12-14 r1)

### eq-affine-of-energy-le
- decl: HarmonicMap/Sphere/Defect.lean:HarmonicMap.eq_affine_of_energy_le
- prose: equality case of eq:defect, general d, finite-dim target: E ≤ d(∫‖u‖² − ‖ū‖²) ⇒ u = ū + v on S^d (l.351).
- status: pending (non-leaf) · parents: [link-classification-d3, link-classification-d4]
- children: [energy-defect-ge, vanish-of-integral-normsq-zero, contdiffon-homext-of-contdiffon]
- sketch: w := u − ū − v. energy-defect-ge + hE: (d+2)∫‖w‖² ≤ 0, so ∫‖w‖² = 0 (integral_nonneg, d+2 > 0).
  homExt w = homExt u − ū − homExt v by rfl; smooth by (hu.sub contDiffOn_const).sub
  (contdiffon-homext-of-contdiffon applied to (firstHarmonic u).contDiff.contDiffOn). vanish-of-integral-normsq-zero
  gives w = 0 on S^d; rearrange. (Stage C: glue scratch-elaborated.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### energy-defect-ge
- decl: HarmonicMap/Sphere/Defect.lean:HarmonicMap.energy_defect_ge
- prose: eq:defect (l.347–350), general d: (d+2)∫‖u − ū − v‖² ≤ E − d(∫‖u‖² − ‖ū‖²).
- status: pending (non-leaf) · parents: [eq-affine-of-energy-le, energy-le-four-c-d4]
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
- status: pending (non-leaf) · parents: [link-classification-d3, link-classification-d4]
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
- status: proven · parents: [eq-affine-of-energy-le, energy-defect-ge, energy-split-firstharmonic, conformalfield-islinkvariation, integral-gradnormsq-mul-inner-mul-inner, integral-inner-mul-fderiv-gradnormsq, integral-normsq-conformalfield, sphere-integral-fderiv-homext-apply] · audit: ac YES (2026-12-14 r1)

#### eq:all subtree (energy-le-three-c-d3)

### linktestfield-islinkvariation
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.linkTestField_isLinkVariation
- prose: W_b = linkTestField u b is a link variation: homExt W_b smooth off 0, ⟪u ξ, W_b ξ⟫ = 0 on S^d (lem:pairs l.362–369).
- status: proven · parents: [energy-le-three-c-d3, eq-all-sum-identity, sum-integral-normsq-linktestfield-orthonormalbasis, energy-le-four-c-d4, shiftedjacobibilin-conformalfield-linktestfield, sq-integral-normsq-firstharmonic-le-pairing-d4] · audit: ac YES (2026-12-14 r1)

### eq-all-sum-identity
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.shiftedJacobiForm_sum_orthonormalBasis
- prose: eq:all (l.373, proof l.380–388), general d, k and any shift h: ∑_α H_h(W_{b_α}) = k h c − (k−2)E − h(k−1)(B − S),
  c = 1 − B, B = ‖ū‖², S = ∫⟪ū,u⟫² (the paper's B(1−ν) = B − S). The h-part is h·∑∫|W_α|² = h(k c − (k−1)(B − S))
  (pointwise ∑|Pb_α|² = k, ∑⟪Pb_α,K u⟫ = k⟪ū,u⟫, ∑|K_{b_α}u|² = B + (k−1)⟪ū,u⟫²), so stating it for every h is exact;
  the orchestrator generalized hShift d → h (2026-12-14).
- status: pending (non-leaf) · parents: [energy-le-three-c-d3, energy-le-four-c-d4]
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
- status: pending (non-leaf) · parents: [shiftedjacobiform-zero-sum-orthonormalbasis]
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
- status: proven · parents: [shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, shiftedjacobiform-zero-clm-comp-self, integral-gradnormsq-mul-inner-mul-inner, integral-inner-conformalfield-clm-comp] · audit: ac YES (2026-12-14 r1)

### rellich-inner-link
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.rellich_inner_link
- prose: ∫|∇⟪b,u⟫|² = ∫|∇u|²⟪b,u⟫² (Green with f = g = y, gradinner-self, laplacian-homext-clm-comp-link with K = innerSL b).
- status: pending (non-leaf) · parents: [shiftedjacobiform-zero-linktestfield-unit]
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
- status: proven · parents: [rellich-inner-link, jacobiform-zero-clm-bilin-vanish, integral-gradnormsq-mul-inner-mul-inner] · audit: ac YES (2026-12-14 r1)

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
- status: proven · parents: [shiftedjacobiform-zero-linktestfield-unit] · audit: ac YES (2026-12-14 r1)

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
- status: proven · parents: [sum-integral-normsq-linktestfield-orthonormalbasis] · audit: ac YES (2026-12-14 r1)

### sphere-inner-average-sq-le
- decl: HarmonicMap/Link/EqAll.lean:HarmonicMap.sphere_integral_inner_average_sq_le
- prose: ∫⟪ū,u⟫² dσ ≤ ‖ū‖² for a sphere-valued link (Cauchy–Schwarz, ‖u‖ = 1, probability measure).
- status: proven · parents: [energy-le-three-c-d3, energy-le-four-c-d4] · audit: ac YES (2026-12-14 r1)

#### eq:defect subtree (energy-defect-ge)

### sphere-pythagoras
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.sphere_pythagoras
- prose: ∫‖u‖² − ‖ū‖² = ∫‖v‖² + ∫‖w‖² for u = ū + v + w (the paper's c = s + (c − s)).
- status: pending (non-leaf) · parents: [energy-defect-ge, energy-le-four-c-d4]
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
- status: proven · parents: [sphere-pythagoras, firstharmonic-inner-residual-zero, sum-integral-normsq-linktestfield-orthonormalbasis, shiftedjacobiform-zero-linktestfield-unit, shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, firstharmonic-projection, firstharmonic-residual-moments, spectral-gap, conformalfield-stress-sum, integral-gradnormsq-mul-inner-firstharmonic, integral-inner-mul-fderiv-gradnormsq, integral-normsq-conformalfield, shiftedjacobibilin-conformalfield, shiftedjacobibilin-conformalfield-linktestfield, sphere-integral-inner-mul-inner, sphere-sq-integral-mul-le, sq-integral-normsq-firstharmonic-le, sum-normsq-adjoint-eq-sphere-integral] · audit: ac YES (2026-12-14 r1)

### energy-split-firstharmonic
- decl: HarmonicMap/Sphere/Defect.lean:HarmonicMap.energy_split_firstHarmonic
- prose: E = d∫‖v‖² + ∫|∇w|² (ū constant; ∫|∇v|² = d∫‖v‖² and ∫⟨∇v,∇w⟩ = d∫⟪v,w⟫ = 0 via Green + λ₁ = d).
- status: pending (non-leaf) · parents: [energy-defect-ge]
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
- status: proven · parents: [energy-split-firstharmonic, shiftedjacobiform-zero-linktestfield-unit, sphere-dirichlet-parseval, shiftedjacobiform-zero-sub-clm-expand, shiftedjacobiform-zero-clm-comp-self, rellich-inner-link, jacobiform-zero-clm-bilin-vanish, firstharmonic-residual-moments, spectral-gap, shiftedjacobibilin-self] · audit: ac YES (2026-12-14 r1)

### integrable-sphere-of-continuouson-density
- decl: HarmonicMap/Sphere/Measure.lean:HarmonicMap.integrable_sphere_of_continuousOn
- prose: φ continuous on {0}ᶜ ⇒ ξ ↦ φ ξ integrable on S^d (used for the degree −2 gradient densities).
- status: proven · parents: [energy-split-firstharmonic, shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, spectral-gap] · audit: ac YES (2026-12-14 r1)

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
- status: proven · parents: [sphere-pythagoras, firstharmonic-residual-moments, firstharmonic-projection, sum-integral-normsq-linktestfield-orthonormalbasis, harmoniccomponentsq-zero-eq-zero, sphericalharmonic-dense] · audit: ac YES (2026-12-14 r1)

### sphere-inner-mean-zero
- decl: HarmonicMap/Sphere/Moments.lean:HarmonicMap.sphere_inner_mean_zero
- prose: ∫⟪ξ,a⟫ dσ = 0. Port aid: roos-j/lean-spherical@f0dde64dcef87118c1d1dc9253e039da8f3f0482 :
  LeanSpherical/Auto/RadialFourierTransform.lean:154 map_unitSurfaceMeasure_linearIsometry (O(d)-invariance).
- status: proven · parents: [firstharmonic-residual-moments, firstharmonic-projection, harmonicpoly-integral-orthogonal] · audit: ac YES (2026-12-14 r1)

### sphere-inner-moment
- decl: HarmonicMap/Sphere/Moments.lean:HarmonicMap.sphere_inner_moment
- prose: ∫⟪ξ,a⟫⟪ξ,b⟫ dσ = ⟪a,b⟫/(d+1). Same port aid as sphere-inner-mean-zero.
- status: proven · parents: [firstharmonic-projection, sum-normsq-adjoint-eq-sphere-integral] · audit: ac YES (2026-12-14 r1)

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
- status: proven · parents: [firstharmonic-projection, sphere-integral-inner-mul-inner] · audit: ac YES (2026-12-14 r1)
- fill note (2026-12-14): signature defect found in /fill — the statement quantified over an arbitrary `[MeasureSpace E]`; without a Borel σ-algebra continuity does not give measurability, so integrals of the continuous integrands can be 0 and the identity fails (σ-algebra counterexample). Fixed by adding `[BorelSpace E]` (mirrors integral-tosphere-smul-spheremeasure); callers are at EuclideanSpace, where the instance resolves. ac re-checked by the fill verifier.

### continuous-sphere-restrict
- decl: HarmonicMap/Calculus/HomExt.lean:HarmonicMap.continuous_sphere_restrict
- prose: homExt u continuous on {0}ᶜ ⇒ ξ ↦ u ξ continuous on the sphere subtype (homExt u = u on the sphere).
  (Orchestrator generalized the hypothesis from ContDiffOn to ContinuousOn.)
- status: proven · parents: [firstharmonic-projection, firstharmonic-residual-moments, firstharmonic-inner-residual-zero, sphere-pythagoras, sum-integral-normsq-linktestfield-orthonormalbasis, shiftedjacobiform-zero-linktestfield-unit, shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, spectral-gap, integral-gradnormsq-mul-inner-firstharmonic, integral-normsq-conformalfield, shiftedjacobibilin-conformalfield, shiftedjacobibilin-conformalfield-linktestfield, sphere-integral-inner-mul-inner, sq-integral-normsq-firstharmonic-le] · audit: ac YES (2026-12-14 r1)

### gradnormsq-add
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradNormSq_add
- status: proven · parents: [energy-split-firstharmonic] · audit: ac YES (2026-12-14 r1)

### laplacian-homext-linear
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.laplacian_homExt_linear
- prose: Δ(homExt L) ξ = −(dim E − 1) L ξ on the unit sphere (λ₁ = d, l.303).
- status: proven · parents: [energy-split-firstharmonic, integral-gradnormsq-mul-inner-mul-inner, sphere-integral-fderiv-homext-apply] · audit: ac YES (2026-12-14 r1)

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
- status: pending (non-leaf) · parents: [spectral-gap]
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
- status: proven · parents: [spectral-gap-scalar, sphere-l2-parseval, sphere-dirichlet-parseval, harmoniccomponentsq-zero-eq-zero, harmoniccomponentsq-one-eq-zero, sphere-dirichlet-eigencomponent] · audit: ac YES (2026-12-14 r1)

### sphere-l2-parseval
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphere_l2_parseval
- prose: HasSum (j ↦ ‖Π_j g‖²) (∫g²) for smooth g on S^d: orthogonality of distinct degrees (eigenvalue bridge + Green)
  and L² completeness of spherical harmonics (TauCeti port or Stone–Weierstrass + Fischer), assembled as IsHilbertSum.
- port aid: TauCetiProject/TauCeti@0cbc0c7478bfe63a61e0380dde483d6e9017c1c2 : Analysis/MvPolynomial/Sphere.lean:511
  eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero (finite Borel measure; fits sphereMeasure).
- status: pending (non-leaf) · parents: [spectral-gap-scalar]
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
- status: proven · parents: [sphere-l2-parseval, sphere-dirichlet-parseval, harmoniccomponentsq-zero-eq-zero, harmoniccomponentsq-one-eq-zero] · audit: ac YES (2026-12-14 r1)

### sphericalharmonic-orthogonal
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphericalHarmonic_orthogonalFamily
- prose: OrthogonalFamily of the degree-j harmonic subspaces: eigenvalue bridge Δ(homExt P) = −λ_j P on S^d + symmetric
  extrinsic Green ⇒ (λ_i − λ_j)⟪Y_i,Y_j⟫ = 0; the only coincidence λ_i = λ_j, i ≠ j is d = 0, {i,j} = {0,1}
  (handled by ∫⟪ξ,a⟫ = 0).
- status: pending (non-leaf) · parents: [sphere-l2-parseval, sphere-dirichlet-parseval]
- children: [harmonicpoly-integral-orthogonal, inner-eq-integral-of-aeeq]
- sketch: orthogonalFamily_iff_pairwise; Submodule.isOrtho_span reduces to generators u =ᵐ P|_S, v =ᵐ Q|_S;
  inner-eq-integral-of-aeeq turns ⟪u,v⟫ into ∫PQ dσ; harmonicpoly-integral-orthogonal. (Wave 5a: glue elaborated.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### harmonicpoly-integral-orthogonal
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.harmonicPoly_integral_orthogonal
- prose: P, Q harmonic homogeneous of degrees i ≠ j ⇒ ∫_{S^d} PQ dσ = 0: Green both ways + eigenvalue bridge give
  (λ_i − λ_j)∫PQ = 0; λ_i = λ_j forces d = 0, {i,j} = {0,1} (sphericaleigenvalue-eq-imp), where ∫ const·⟪ξ,a⟫ = 0.
- status: pending (non-leaf) · parents: [sphericalharmonic-orthogonal]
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
- status: proven · parents: [harmonicpoly-integral-orthogonal] · audit: ac YES (2026-12-14 r1)

### evalpoly-homogeneous-one-linear
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.evalPoly_homogeneous_one_linear
- prose: a homogeneous polynomial of degree 1 evaluates to ξ ↦ ⟪ξ, a⟫ with a i = coeff (single i 1) Q (Mathlib
  homogeneousSubmodule_one_eq_span_X + PiLp.inner_apply; no ready statement). Also usable for sphericalharmonic-one-eq-linear.
- status: proven · parents: [harmonicpoly-integral-orthogonal] · audit: ac YES (2026-12-14 r1)

### inner-eq-integral-of-aeeq
- decl: HarmonicMap/Analysis/L2Parseval.lean:HarmonicMap.inner_eq_integral_of_aeeq
- prose: ⟪u, v⟫_{L²} = ∫ f g for a.e. representatives f, g (L2.inner_def + integral_congr_ae).
- status: proven · parents: [sphericalharmonic-orthogonal] · audit: ac YES (2026-12-14 r1)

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
- status: pending (non-leaf) · parents: [sphere-l2-parseval, sphere-dirichlet-parseval]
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
- status: proven · parents: [sphere-l2-parseval] · audit: ac YES (2026-12-14 r1)

### hassum-norm-sq-orthogonalprojection
- decl: HarmonicMap/Analysis/L2Parseval.lean:HarmonicMap.hasSum_norm_sq_orthogonalProjectionOnto
- prose: orthogonal family of complete subspaces with dense span ⇒ HasSum ‖Π_i x‖² ‖x‖² (IsHilbertSum.mkInternal,
  linearIsometryEquiv, lp.hasSum_norm).
- status: proven · parents: [sphere-l2-parseval] · audit: ac YES (2026-12-14 r1)

### sphere-dirichlet-parseval
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphere_dirichlet_parseval
- prose: HasSum (j ↦ λ_j‖Π_j g‖²) (∫|∇ homExt g|²): extrinsic eigenvalue bridge Δ(homExt P)(ξ) = −λ_j P(ξ) for harmonic
  homogeneous P of degree j (Δ(r^{−j}P) = −j(j+d−1) r^{−j−2}P via Euler), sphere-green-identity, L²-Parseval.
- status: pending (non-leaf) · parents: [spectral-gap-scalar]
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
- status: proven · parents: [sphere-dirichlet-parseval] · audit: ac YES (2026-12-14 r1)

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
- status: pending (non-leaf) · parents: [spectral-gap-scalar]
- children: [memlp-sphere-of-continuouson, sphericalharmonic-one-eq-linear, spherical-harmonic-finitedimensional]
- sketch: MemLp from continuity; unfold the dite; ‖Π₁f‖² = 0 ⇔ f ∈ (Π₁)ᗮ; sphericalharmonic-one-eq-linear + span_induction
  reduce to ⟪⟪·,a⟫, f⟫ = ∫⟪ξ,a⟫ g = 0 (h1; L2.inner_def, coeFn_toLp). (Wave 3b: glue elaborated green.)
- audit: ds YES (2026-12-14 glue) · ac YES (2026-12-14 r1) · gc YES (2026-12-14 glue)

### sphericalharmonic-one-eq-linear
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphericalHarmonic_one_eq
- prose: sphericalHarmonic d 1 = span of the a.e.-classes of the linear forms ξ ↦ ⟪ξ,a⟫ (degree-1 homogeneous polynomials are
  linear forms, automatically harmonic).
- status: proven · parents: [harmoniccomponentsq-one-eq-zero] · audit: ac YES (2026-12-14 r1)

### harmoniccomponentsq-nonneg
- decl: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.harmonicComponentSq_nonneg
- status: proven · parents: [spectral-gap-scalar] · audit: ac YES (2026-12-14 r1)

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
- status: pending (non-leaf) · parents: [energy-split-firstharmonic, sphere-integral-laplacian-zero, sphere-dirichlet-parseval, jacobiform-zero-clm-bilin-vanish, rellich-inner-link, harmonicpoly-integral-orthogonal, sphere-dirichlet-eigencomponent, integral-gradnormsq-mul-inner-mul-inner, integral-normsq-conformalfield, shiftedjacobibilin-conformalfield, sphere-integral-fderiv-homext-apply]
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
- status: proven · parents: [sphere-green-identity, energy-split-firstharmonic, shiftedjacobiform-zero-linktestfield-unit, shiftedjacobiform-zero-sub-clm-expand, jacobiform-zero-clm-bilin-vanish, spectral-gap, shiftedjacobibilin-conformalfield] · audit: ac YES (2026-12-14 r1)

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
- status: proven · parents: [sphere-green-identity] · audit: ac YES (2026-12-14 r1)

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
- status: proven · parents: [harmonicpoly-integral-orthogonal, sphere-dirichlet-eigencomponent]
  · audit: ac YES (2026-12-14 r1)

### contdiffon-homext-evalpoly
- decl: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.contDiffOn_homExt_evalPoly
- prose: homExt of a polynomial restriction is C^∞ off 0 (contdiffon-homext-of-contdiffon ∘ polynomial smoothness).
- status: proven · parents: [harmonicpoly-integral-orthogonal, sphere-dirichlet-eigencomponent] · audit: ac YES (2026-12-14 r1)

### gradinner-comm
- decl: HarmonicMap/Calculus/GradInner.lean:HarmonicMap.gradInner_comm
- prose: gradInner f g = gradInner g f (real_inner_comm termwise).
- status: proven · parents: [jacobiform-zero-clm-bilin-vanish, harmonicpoly-integral-orthogonal, sphere-dirichlet-eigencomponent, integral-gradnormsq-mul-inner-mul-inner, sphere-integral-fderiv-homext-apply] · audit: ac YES (2026-12-14 r1)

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
- status: pending · parents: [sq-integral-normsq-firstharmonic-le-pairing-d4]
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
- status: pending · parents: [sq-integral-normsq-firstharmonic-le-pairing-d4]
- children: [shiftedjacobiform-add-smul]
- sketch: 0 ≤ ΣH(W_i + tV_i) is a quadratic in t (shiftedjacobiform-add-smul); its discriminant is ≤ 0.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### inner-conformalfield-eq-zero
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.inner_conformalField_eq_zero
- prose: LEAF. u · Z_a = 0 on S^d (differentiate |homExt u|² = 1).
- status: proven · parents: [conformalfield-islinkvariation]
- audit: ac YES (2026-12-16 r1)

### conformalfield-islinkvariation
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.conformalField_isLinkVariation
- prose: Z_a is an admissible link variation.
- status: pending · parents: [shiftedjacobibilin-conformalfield, integral-inner-conformalfield-clm-comp, shiftedjacobibilin-conformalfield-linktestfield, integral-normsq-conformalfield, sq-integral-normsq-firstharmonic-le-pairing-d4]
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
- status: pending · parents: [integral-inner-conformalfield-clm-comp, shiftedjacobibilin-conformalfield-linktestfield, sq-integral-normsq-firstharmonic-le-pairing-d4]
- children: [conformalfield-islinkvariation, contdiffon-gradnormsq, continuouson-gradinner, continuouson-laplacian-contdiffon, continuous-sphere-restrict, integrable-sphere-of-continuous, laplacian-homext-conformalfield, sphere-green-identity]
- sketch: Green moves the gradient pairing to −∫ΔZ_a·V; insert the linearized equation; the u-component dies against V.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### integral-inner-conformalfield
- decl: HarmonicMap/Link/Conformal.lean:HarmonicMap.integral_inner_conformalField
- prose: ∫Z_a·b = d/(d+1)⟨Aa,b⟩, A = firstHarmonic u.
- status: pending · parents: [shiftedjacobibilin-conformalfield-linktestfield]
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
- status: pending · parents: [sq-integral-normsq-firstharmonic-le-pairing-d4]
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
- status: pending · parents: [conformalfield-stress-sum]
- children: [integral-inner-mul-fderiv-gradnormsq, integral-normsq-conformalfield]
- sketch: Combine the two previous integral identities (ring).
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### integral-gradnormsq-mul-inner-mul-inner
- decl: HarmonicMap/Link/Stress.lean:HarmonicMap.integral_gradNormSq_mul_inner_mul_inner
- prose: eq:stress, second identity: ∫|∇u|²⟨u,b⟩⟨ξ,a⟩ = d/(d+1)⟨Aa,b⟩.
- status: pending · parents: [integral-gradnormsq-mul-inner-firstharmonic]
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
- status: pending · parents: [integral-inner-conformalfield, integral-inner-mul-fderiv-gradnormsq]
- children: [contdiffon-homext-of-contdiffon, gradinner-comm, gradinner-homext-inner-right, laplacian-homext-linear, sphere-green-identity]
- sketch: D(homExt g)a = ⟨∇g,∇⟨ξ,a⟩⟩ on S^d; Green; −Δ⟨ξ,a⟩ = d⟨ξ,a⟩.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### sphere-integral-inner-mul-inner
- decl: HarmonicMap/Sphere/FirstMoment.lean:HarmonicMap.sphere_integral_inner_mul_inner
- prose: ∫⟨ξ,a⟩⟨u,b⟩ = ⟨Aa,b⟩/(d+1), A = firstHarmonic u.
- status: pending · parents: [integral-inner-conformalfield, integral-gradnormsq-mul-inner-mul-inner]
- children: [continuous-sphere-restrict, firstharmonic-apply, integrable-sphere-of-continuous]
- sketch: firstharmonic-apply paired with b.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### sum-normsq-adjoint-eq-sphere-integral
- decl: HarmonicMap/Sphere/FirstMoment.lean:HarmonicMap.sum_normSq_adjoint_eq_sphere_integral
- prose: Σ_α|Aᵗb_α|² = (d+1)∫|Aξ|² for a linear A and an orthonormal target basis.
- status: pending · parents: [integral-gradnormsq-mul-inner-firstharmonic, sq-integral-normsq-firstharmonic-le-pairing-d4, energy-le-four-c-d4]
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
- status: pending · parents: [laplacian-homext-conformalfield]
- children: [conformalfield-smul]
- sketch: conformalfield-smul with r = |x|⁻¹.
- audit: cv n/a · ds YES (2026-12-16 compiled) · ac YES (2026-12-16 r1) · gc YES (2026-12-16 compiled)

### contdiffon-conformalfield
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.contDiffOn_conformalField
- prose: LEAF. Z_a is C^∞ off 0.
- status: proven · parents: [conformalfield-islinkvariation, laplacian-homext-conformalfield, integral-normsq-conformalfield]
- audit: ac YES (2026-12-16 r1)

### fderiv-conformalfield-apply-self
- decl: HarmonicMap/Calculus/ConformalField.lean:HarmonicMap.fderiv_conformalField_apply_self
- prose: LEAF. Euler: DZ_a(x)x = −Z_a(x) off 0.
- status: proven · parents: [laplacian-homext-conformalfield]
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
- status: proven · parents: [laplacian-homext-conformalfield]
- audit: ac YES (2026-12-16 r1)

### laplacian-norm
- decl: HarmonicMap/Calculus/Laplacian.lean:HarmonicMap.laplacian_norm
- prose: LEAF. Δ|x| = (dim E − 1)/|x| off 0.
- status: proven · parents: [laplacian-homext-conformalfield]
- audit: ac YES (2026-12-16 r1)

### laplacian-fderiv-apply
- decl: HarmonicMap/Calculus/Laplacian.lean:HarmonicMap.laplacian_fderiv_apply
- prose: LEAF. Δ(∂_a f) = ∂_a(Δf) for C³ f.
- status: proven · parents: [laplacian-homext-conformalfield]
- audit: ac YES (2026-12-16 r1)

### contdiffon-gradnormsq
- decl: HarmonicMap/Calculus/Laplacian.lean:HarmonicMap.contDiffOn_gradNormSq
- prose: LEAF. |∇f|² is C^∞ on an open set where f is.
- status: proven · parents: [laplacian-homext-conformalfield, shiftedjacobibilin-conformalfield, integral-normsq-conformalfield, integral-inner-mul-fderiv-gradnormsq, conformalfield-stress-sum, integral-gradnormsq-mul-inner-firstharmonic, sq-integral-normsq-firstharmonic-le]
- audit: ac YES (2026-12-16 r1)

### isharmonicmapon-homext-compl-zero
- decl: HarmonicMap/Calculus/Harmonic.lean:HarmonicMap.isHarmonicMapOn_homExt_compl_zero
- prose: LEAF. The harmonic equation on S^d holds off 0 for a degree-0 extension.
- status: proven · parents: [laplacian-homext-conformalfield]
- audit: ac YES (2026-12-16 r1)

