# BLUEPRINT_PROGRESS

## Iteration log

### 2026-12-13 — iteration 1 (Stage A)

- Baseline commit `4e842d9` (statement files, REUSE.md, STATEMENT_PLAN.md). `main.tex` and `CLAUDE.md`
  left untracked on purpose (the user's unpublished paper and conventions; not committed without asking).
- Stage A: headline `main_n4` and the frozen intermediate statements are already declared in their final
  file `HarmonicMap/Statement.lean`; `lake build` green (3 `sorry`). Conventions pinned in BLUEPRINT.md.
- Next: Stage B — 3 independent decompositions each for `link-of-homogeneous` and
  `link-classification-d3`, then one reconciler each (Workflow).

### 2026-12-14 — iterations 2–3 (Stage B)

- Six independent decompositions returned (3 per node). Reconciler for `link-of-homogeneous` returned
  (raw JSON saved to `.blueprint/stageB-link-of-homogeneous.json`): 10 children + def `sepTestField`, all
  signatures and the full parent glue elaborated together in a scratch file (sorry warnings only). No MATH
  CHOICE requiring the user (d ∈ {0,1} handled inside radial-hardy-sharp, per the keep-all-d decision).
- Orchestrator corrections while persisting: statuses `infra` → `leaf` for not-yet-existing lemmas; parent links
  rewired to actual glue usage (top glue uses 6 children; gradient/scaling/polar lemmas hang under
  second-variation-separation so they stay reachable through glue). radial-hardy-sharp, second-variation-separation
  and gradnormsq-septestfield marked pending for Stage C expansion.
- Waiting: reconciler for `link-classification-d3`.

### 2026-12-14 — iteration 4 (Stage B persisted, layers materialized, Stage C launched)

- link-classification-d3 reconciler returned (`.blueprint/stageB-link-classification-d3.json`): 14 children + defs
  gradInner, sphereAverage, firstHarmonic; full glue elaborated in scratch.
- Orchestrator fixes: (1) `[FiniteDimensional ℝ F]` added to lemmas integrating F-valued maps (spectral_gap,
  firstHarmonic_projection, energy_defect_ge, eq_affine_of_energy_le) — without a complete target the Bochner
  integral is 0 and spectral_gap would be FALSE (constant g); (2) eq:defect assembly promoted from d = 3 glue to the
  general-d nodes energy-defect-ge / eq-affine-of-energy-le (reused by d = 4).
- Ported DG polar integration verbatim to `HarmonicMap/Port/Polar.lean` (namespace HarmonicMap; compiles, no sorry)
  → integral-polar / integral-ioipow are `infra`.
- Materialized all layer-2 signatures (25 declarations) + 4 defs in final files; `lake build` green.
  Note: first build attempt OOM'd (bad_alloc) on parallel elaboration; a rerun succeeded.
- Commit `de76ca8`.
- Stage C launched: Workflow run `wf_d9307966-772` (task `w6214ltt0`), 10 expansion lean-workers (concurrency 5) on
  spectral-gap, sphere-green-identity, energy-defect-ge, eq-affine-of-energy-le, orthogonal-of-affine,
  energy-le-three-c-d3, second-variation-separation, gradnormsq-septestfield, firstharmonic-projection,
  radial-hardy-sharp.

### 2026-12-14 — iteration 5 (Stage C wave 1: 6/10 expansions materialized)

- Returned and saved (`.blueprint/stageC-*.json`): eq-affine-of-energy-le, energy-defect-ge, energy-le-three-c-d3,
  orthogonal-of-affine, spectral-gap, sphere-green-identity. All decompose; parent glue scratch-elaborated for all but
  spectral-gap (children elaborated, glue sketch only).
- Orchestrator decisions:
  - orthogonal-of-affine: on-disk statement FALSE for d = 0 (two-point S⁰ witness, see BLUEPRINT); added `hd : 1 ≤ d`.
  - contdiffon-homext-residual merged into the general leaf contdiffon-homext-of-contdiffon (dedup).
  - eq-all-sum-identity generalized from h = hShift d to arbitrary h (verified: the h-part is h·∑∫|W_α|² =
    h(kc − (k−1)(B − S)) pointwise-summed, so the identity is exact for every h).
  - firstharmonic-inner-residual-zero declared as a shared pending node (proposed by the energy-defect-ge expansion).
  - Placement: new files Defs/LinkTestField (def linkTestField), Calculus/Continuity, Sphere/Polar (shared radial ×
    angular splitter, general d), Link/AffineEnergy, LinearAlgebra/Isometry.
  - Dedup re-checks: no Mathlib continuity lemma for Δ (grep Laplacian.lean, Harmonic/*); no project homExt scaling /
    isometry-matrix lemmas (grep).
- 26 new declarations materialized; `lake build` green (5824 jobs). First attempt hit transient olean read failures
  (memory pressure with 4 agents compiling), then two genuine elaboration fixes (missing `open MeasureTheory`;
  `Sphere/Polar` needed `Defs.Sphere` for the EuclideanSpace measure instance).
- BLUEPRINT.md: 53 nodes; d3 subtree rewritten with rewired parents.
- Still in flight in `wf_d9307966-772`: second-variation-separation, gradnormsq-septestfield, firstharmonic-projection,
  radial-hardy-sharp.

### 2026-12-14 — iteration 6 (Stage C wave 1: 8/10 materialized; wave 2a running)

- Returned: gradnormsq-septestfield (decompose: gradnormsq-smul-apply, gradient-comp-norm, existing
  fderiv-homext-radial-zero; glue elaborated), radial-hardy-sharp (decompose: TauCeti port leaf
  radialhardy-weighted-port at m = d − 2 + own leaf radialhardy-sharp-low for d ∈ {0,1}; glue elaborated).
- Expansion's scope option "add 2 ≤ d to radial-hardy-sharp" rejected: link_of_homogeneous keeps all d (user decision).
- TauCeti statement re-verified verbatim (Sharp.lean:126) and declared as a port leaf in the new file
  `HarmonicMap/Port/RadialHardySharp.lean` with attribution header (proof to be ported in /fill).
- Build green (5848 jobs) after one import fix (Lebesgue measure instance via IntegralEqImproper).
- Wave 2a (`wf_54d8640f-9ec`, spectral-gap-scalar + eq-all-sum-identity) running; wave 1 still running
  second-variation-separation, firstharmonic-projection.

### 2026-12-14 — iteration 7 (Stage C wave 1 complete; wave 2b launched)

- Wave 1 (`wf_d9307966-772`) finished 10/10. Last two materialized: firstharmonic-projection (decompose:
  firstharmonic-apply, continuous-sphere-restrict + existing moments/probability; glue elaborated green),
  second-variation-separation (decompose into 9 children; glue PROVED in scratch to zero sorry).
- Dedup: expansion child `homExt_smul` = existing `homExt_smul_eq` (merged). continuous_sphere_restrict hypothesis
  generalized ContDiffOn → ContinuousOn. integral-radial-angular-tosphere made a non-leaf over the ported
  integral-polar / integral-ioipow (keeps the port nodes reachable). Advisory: integral-radial-smul-homogeneous-negtwo
  could also be glued from integral-radial-angular-tosphere + an integrability leaf.
- Build green; BLUEPRINT.md 65 nodes; commits `8a7f5be`, `2c856b2`.
- Wave 2b launched (`wf_994e86ec-dc6`, script `.blueprint/wave2b.js`, concurrency 3): sphere-pythagoras,
  energy-split-firstharmonic, firstharmonic-residual-moments, firstharmonic-inner-residual-zero (suggested short
  route for the last: v linear ⇒ ∫⟪v,w⟫ = ∑ᵢ⟪v eᵢ, ∫⟪ξ,eᵢ⟫•w⟫ = 0 from residual moments part 2).
- Wave 2a (`wf_54d8640f-9ec`: spectral-gap-scalar, eq-all-sum-identity) still running.

### 2026-12-14 — iterations 8–10 (wave 2a done; wave 2b partial; wave 3a running)

- eq-all-sum-identity → children shiftedjacobiform-zero-sum-orthonormalbasis, sum-integral-normsq-linktestfield-
  orthonormalbasis (both pending, wave 3a running `wf_e882239f-48a`); h-generalization re-verified exact (`c1f1f38`).
- spectral-gap-scalar → new Defs/Harmonics.lean (sphericalEigenvalue, sphericalHarmonic, instFiniteDimensional leaf,
  harmonicComponentSq) + Sphere/Parseval.lean (2 Parseval + 2 low-degree pending nodes, 2 trivial leaves); glue
  elaborated with no own sorry. Design route B (own API on the pinned Mathlib; port-vs-rebuild of L² completeness
  deferred to sphere-l2-parseval). (`e9e17fa`)
- firstharmonic-residual-moments → pure glue over existing nodes (no new decls).
- D.4 graph checker added (`.blueprint/graph.awk`); one missing parent link fixed (`98cee39`); graph clean at 74 nodes.
- Wave 3b script ready (`.blueprint/wave3b.js`: sphere-l2-parseval, sphere-dirichlet-parseval,
  harmoniccomponentsq-zero/one-eq-zero, with pre-agreed shared helper ids for dedup); launch when ≤2 agents remain.

## Commits

- `4e842d9` State the smooth classification for n = 4 and its link-level reduction.
- `de76ca8` Declare the top layers of the n = 4 proof tree; port polar integration.
- `b5df9e5` Record the blueprint progress for the declared layers.
- `bc942c3` Declare the eq:defect, eq:all, Green and rigidity subtrees for d = 3.
- `28cd845` Declare integrability of continuous fields on the sphere as a shared leaf.
- `8a7f5be` Declare the sharp radial Hardy split and the gradient of the separated test field.
- `2c856b2` Declare the separation-of-variables and first-harmonic projection subtrees.
- `332334d` Record progress on the expansion of the d = 3 tree.
- `c1f1f38` Split the eq:all identity into its Jacobi-form and L2 parts.
- `2e4b47e`, `997801e`, `98cee39` Progress records; graph-link fix and checker.
- `e9e17fa` Declare the spherical-harmonic API and the scalar spectral-gap decomposition.
- `16eb3e5` Progress record. `4ca44e5` Split the Jacobi-form sum of eq:all.
- `8a753e5` Progress record. `b0b622a` Wire Pythagoras, the energy split and first-harmonic orthogonality.
- `e51242d`, `d1a0279` Progress record; audit tooling. `280eed2` L2 sum of eq:all. `29b3dc4` L2 Parseval reduced.
- `9905592`, `5b2c9a7` Progress record; glue tooling. `eb7916d` Per-vector Jacobi identity reduced.
- `3f8af4a` Progress record. `4ec5624` Dirichlet Parseval and degree-0 component reduced.
- `f39d12f`, `566fc4d` Progress records. `1f2035c` Degree-1 component reduced. `f796720` Orthogonality and density reduced.
- `aedce7e` Progress record. `30f657d` Jacobi invariance and Rellich reduced.
- `d33b5d5` Audit tooling. `4d963ca` Distinct-degree orthogonality and Dirichlet eigencomponent reduced.
- `c17a723`, `f1af998` Audit records and the integrability child. `519c1fc` Finite dimension for the separated test field.
  `dd20822` Round-2 record. `bbbe8b0` Round-1 verdicts recorded. `e89de51` Subtree completeness sweep record.
  `f15a5d8` gradinner-self edge for the Jacobi bilinear vanishing lemma; one parent link repaired. `caa3ca7` Round-2 record.
  `9af4fb3` Integrability children for the vector spectral gap. `242864a`, `9928ab3` Laplacian glue hint; resume note.
  `5479811` Round-3 record + Jacobi glue hint. `c3b043d` Glue-sweep tooling (hints, olean-based checks).
  `66ae58a` Round-4 record; headline glue hints. `52f3dc9` Glue-sweep launch + checker.
  `35d3ab0` Glue: energy bound (d = 3), summed eq:all identity, Jacobi invariance, L2 Parseval.
  `c999c66` Progress record. `d04d1f1` Glue: Jacobi expansion, zero-shift basis sum, Pythagoras, Dirichlet Parseval.
  `207f004` Progress record. `171c620` Glue: Jacobi bilinear vanishing, self-composition, residual moments.
  `2afc935` Glue: main_n4 (Statement.lean reordered, statements unchanged), L2 basis sum of eq:all.
  `4587a3f` Glue: first-harmonic projection. `549674c` Glue: degree-0/degree-1 components, harmonic orthogonality.
  `18682b6` Glue: unit test-field Jacobi identity, first-harmonic/residual orthogonality.
  `4404ed5` Glue: link_of_homogeneous, link_classification_d3 (Statement.lean sorry-free).
  `54b5381` Glue: spherical-harmonic density. `61aacf3` Glue: all remaining non-leaves (sweep complete).
  `6442dcd` Progress: sweep complete, final completeness audit launched.

## Iterations 16–17 (archived from the resume pointer)

- Iteration 16: waves 3b and 5a complete. Orthogonality → harmonicpoly-integral-orthogonal (pending, wave 7a) + an L² inner
  leaf; density (route B, rebuilt on the pin) → new def sphereRestrict + separates-points leaf + Fischer-membership leaf
  (sphere-restrict-tolp-mem-isup, TauCeti fischerEquiv as port aid). Shared leaves declared ahead:
  laplacian-homext-harmonic-poly, contdiffon-homext-evalpoly, gradinner-comm, sphericaleigenvalue-eq-imp (parents wired by
  waves 6b/7a). Removed orphan helpers integrable_sphere_of_continuousOn_homExt and sphereRestrict_apply (`f796720`).
  105 nodes, graph clean.
- Iteration 17: wave 6a complete. Invariance → expand / bilin-vanish / comp-self non-leaves + gradnormsq-sub and
  contdiffon-homext-clm-comp leaves; Rellich is pure glue (`30f657d`). 110 nodes, graph clean.

## Iterations 18–19

- Iteration 18: Stage D round 1 launched on the 108 settled nodes (`wf_41061b4c-10a`, 77 tasks) while waves 6b/7a ran.
  First returns: radial-hardy-sharp dependency PASS (glue compiled by the auditor from its two children); citations of
  radialhardy-weighted-port, integral-polar, integral-ioipow PASS (ADVISORY: qinz1yang line numbers 179→178, 88→87).
- Iteration 19: waves 7a and 6b complete → Stage C COMPLETE. harmonicpoly-integral-orthogonal = glue over six existing
  nodes + two new leaves evalpoly-homogeneous-zero-const / evalpoly-homogeneous-one-linear (RoundHarmonics.lean);
  sphere-dirichlet-eigencomponent = glue over five existing nodes, no new declarations. All "(to be wired)" parents
  wired; over-long line in Parseval.lean fixed. 112 nodes (2 infra, 73 leaf, 37 pending non-leaf), graph clean, build
  green (`4d963ca`). Audit of the new subtree launched (`wf_8303fcd0-290`, 7 tasks incl. a Parseval-subtree
  completeness pass).
- Iteration 20: subtree audit `wf_8303fcd0-290` COMPLETE, 0 BLOCKING, 0 ADVISORY: D.2 (both lenses) PASS on
  harmonicpoly-integral-orthogonal and sphere-dirichlet-eigencomponent; D.3/D.3b PASS on those two and on the evalpoly
  leaves; D.3a completeness PASS on the Parseval subtree (cosmetic note: sphericalharmonic-orthogonal lists
  inner-eq-integral-of-aeeq as a child while its siblings inline that bridge). Verdicts recorded with the new helper
  `.blueprint/setaudit.awk`. Main run `wf_41061b4c-10a`: 10/77 tasks returned, 0 BLOCKING.
- Iteration 21: main run at 22/77, 0 BLOCKING. ADVISORY applied (D.2 quantitative on the first-harmonic subtree):
  integrable-sphere-of-continuous added as an explicit child of firstharmonic-projection and
  firstharmonic-residual-moments (both need integrability of continuous functions on the sphere for the Fubini swap /
  integral_sub; the auditor compiled part 1 green only with it). DIRTY for D′ round 2: D.2 of those two nodes.
- Iteration 22 (resumed 07:35 after an interruption): main run at 69/77. FIRST BLOCKING (D.3b): septestfield-admissible
  lacked [FiniteDimensional ℝ E] — HasCompactSupport of the radial-shell support fails in infinite dimension (auditor
  compiled a refutation forcing FiniteDimensional ℓ²). FIXED: binder added to sepTestField_isAdmissibleVariation (sole
  consumer link-of-homogeneous instantiates E = EuclideanSpace, no frozen statement touched); grep found no other
  declaration with the same gap; build green. ADVISORY applied: Mathlib-glue notes added to the sketches of
  link-of-homogeneous (M > 0, c ↓ h limit) and sphere-integral-laplacian-zero (integral_eq_zero_of_forall_integral_inner,
  integrability). Logged, not applied: spectral-gap-scalar lists spherical-harmonic-finitedimensional unused (cosmetic).
  DIRTY for round 2: septestfield-admissible (D.3, D.3b), link-of-homogeneous (D.2 ×2, D.3, D.3b),
  sphere-integral-laplacian-zero (D.2 ×2), firstharmonic-projection and firstharmonic-residual-moments (D.2 ×2).
- Iteration 23: Stage D round 1 COMPLETE (`wf_41061b4c-10a`, 77/77 tasks, 18.2 h wall incl. a usage-limit pause at
  ~04:10–06:20): blockingCount = 1 (septestfield-admissible, fixed in `519c1fc`). Whole-headline completeness: both
  passes compiled the full glue of main-n4 and link-classification-d3 from on-disk children. Verdicts recorded in
  BLUEPRINT.md: 138 fields (104 ac, 31 ds, 3 cv) + the 6 from the subtree run; the only nodes not YES are the five
  dirty ones under round 2 (`wf_c1354be7-6dd`). Gap noted: the D.3a passes stayed at the headline level, so a
  subtree-level D.3a sweep must run on the final structure before Stage G / exit.

- Iteration 24 (08:01): round 2 at 3/4 tasks, subtree D.3a sweep at 3/6 batches, 0 BLOCKING so far. ADVISORY applied
  (D.3a on the Jacobi/rigidity subtree): jacobiform-zero-clm-bilin-vanish gains child gradinner-self (its integral_sub
  needs integrability of |∇u|²⟪W, Ku⟫, i.e. continuity of gradNormSq(homExt u), obtained by rewriting it as
  gradInner(homExt u)(homExt u)); its ds set back to NO → DIRTY for round 3 (D.2 ×2). Graph check also caught a missing
  back-link firstharmonic-residual-moments → gradinner-self (child listed, parent missing); fixed. 112 nodes, graph clean.

- Iteration 25 (08:25): round 2 `wf_c1354be7-6dd` COMPLETE, 4/4 tasks, blockingCount 0: D.2 (logical +
  quantitative) PASS on link-of-homogeneous, sphere-integral-laplacian-zero (Lean-certified twice from the sole child),
  firstharmonic-projection, firstharmonic-residual-moments; D.3 + D.3b PASS (Lean-checked) on septestfield-admissible and
  link-of-homogeneous. Recorded as r2. ADVISORY applied: the sketch of sphere-integral-laplacian-zero cited the non-child
  continuouson-laplacian-contdiffon for integrability; rewritten to the compiled case-split route (integral_of_not_completeSpace
  / integral_undef / integral_eq_zero_of_forall_integral_inner_eq_zero), so its ds stays NO → round 3. Logged, not applied:
  the Fubini swap in firstharmonic-projection needs product integrability on sphere × sphere (pure Mathlib glue).
  Round 3 `wf_6f73d402-b6a` launched: D.2 ×2 on jacobiform-zero-clm-bilin-vanish and sphere-integral-laplacian-zero.

- Iteration 26 (08:10): D.3a sweep at 5/6 batches. BLOCKING (omitted-node, eq:defect subtree): spectral-gap reduces
  the vector gap to the scalar gap over stdOrthonormalBasis components, which needs integrability for
  integral_comp_comm (h0/h1 transfer) and integral_finsetSum (summing component integrals) — confirmed on the pin
  (Bochner/Basic.lean:247, Bochner/ContinuousLinearMap.lean:70); no child supplied it. FIXED by adding the five existing
  leaves continuous-sphere-restrict, integrable-sphere-of-continuous, integrable-sphere-of-continuouson-density,
  continuouson-gradinner, gradinner-self as children (back-links added; sketch extended); no new declaration, no
  signature change, so its parent energy-defect-ge is not dirtied. Graph clean (112). Round 4 `wf_204260be-2c4`: D.2 ×2
  + D.3a on spectral-gap (and spectral-gap-scalar for the completeness pass).

- Iteration 27 (08:14): subtree-level D.3a sweep `wf_c3023b46-a81` COMPLETE (6/6 batches, 33 non-leaf nodes): 30 PASS, many
  Lean-checked; 2 BLOCKING, 2 ADVISORY. (a) spectral-gap missing integrability children — fixed in `9af4fb3`, re-audit in
  round 4. (b) sphere-integral-laplacian-zero "needs continuouson-laplacian-contdiffon for integrability" — REFUTED BY
  GROUND TRUTH, not downgraded: the claim cites the pre-iteration-25 sketch line, and the case-split proof from the sole
  child sphere-green-identity (by_cases CompleteSpace / Integrable; integral_of_not_completeSpace, integral_undef,
  integral_eq_zero_of_forall_integral_inner_eq_zero) compiled here with `lake env lean`, exit 0, no warnings (kept as
  `.blueprint/hints/sphere_integral_laplacian_zero.lean` for the glue sweep). Round 3 re-audits this node on the current
  sketch. ADVISORY: (c) jacobiform-zero-clm-bilin-vanish gradinner-self edge — applied in iteration 24; (d)
  firstharmonic-projection Fubini needs product integrability on sphere × sphere — second report, still glue (compact
  product, IsFiniteMeasure.prod, Continuous.integrable_of_hasCompactSupport), logged, not applied.

- Iteration 28 (08:20): round 3 `wf_6f73d402-b6a` COMPLETE, 2/2 tasks, blockingCount 0: D.2 (logical + quantitative)
  PASS on jacobiform-zero-clm-bilin-vanish and sphere-integral-laplacian-zero, each proved in Lean from exactly its listed
  children. Recorded ds YES r3. Orchestrator re-compiled the auditor full proof of the Jacobi bilinear vanishing lemma
  (exit 0, statement byte-identical to the on-disk signature) and kept it as
  `.blueprint/hints/jacobiForm_zero_CLM_bilin_vanish.lean`. Round 4 (spectral-gap) at 1/3, clean so far.

- Iteration 29 (08:27): round 4 `wf_204260be-2c4` COMPLETE, 3/3 tasks, blockingCount 0: D.2 logical (Lean-checked
  steps) + quantitative PASS and D.3a PASS on spectral-gap and spectral-gap-scalar. Recorded ds YES r4. No audit field
  is NO any more (every ds/ac/cv YES; gc NO on the 37 non-leaves pending Stage G). STAGE D′ CONVERGED on the current
  state: rounds 3 and 4 covered every node changed since round 2, zero BLOCKING. Glue hints added for main_n4 and
  link_classification_d3 (auditor headline assemblies, re-compiled here, exit 0). Statement.lean is imported only by
  the aggregate, so its glue may import the Link/Sphere files without a cycle. Stage G tooling: workers check with
  `lake env lean` on a scratch copy (tested on Green.lean, 18 s) and never run `lake build`; the orchestrator runs the
  full build and the per-node checks after the sweep.

- Iteration 30 (08:35): STAGE G launched — `wf_12930faf-184` (`.blueprint/stageG.js`, args saved as
  `.blueprint/stageG-args.json`): 37 non-leaf nodes in 12 files, one lean-worker per file (serial within a file,
  top-down), 4 files at a time, longest chains first (Parseval 8, EqAll 6, JacobiForm 4, RoundHarmonics 4, ...). Workers
  read the sketch and children from BLUEPRINT.md, use hints where present (4 nodes), and check with `lake env lean` on a
  scratch copy. New `.blueprint/verifyGlue.sh` (body-level sorry check per non-leaf node): baseline 0/37 glued.

- Iteration 31 (08:36): glue sweep at 4/37 GLUED — jacobiform-zero-sub-clm-invariance, energy-le-three-c-d3,
  eq-all-sum-identity, sphere-l2-parseval. Verified per node: body sorry-free (verifyGlue.sh), only `sorry` lines removed in
  the diff (no statement or import change), reported children = exactly the BLUEPRINT child list, axioms = standard
  three + sorryAx. The three changed files elaborate (exit 0) and were committed on request as `35d3ab0`; gc/ds fields
  are set after the full build at the end of the sweep.

- Iteration 32 (08:45): glue sweep at 8/37 bodies sorry-free on disk, 7 reported GLUED (new: zero-shift basis sum,
  sphere-pythagoras, sphere-dirichlet-parseval; children used = exactly the BLUEPRINT lists: 2, 6, 10). Diff scan: only
  `sorry` lines removed, no added sorry/axiom/admit/native_decide, no new top-level declarations; JacobiForm.lean and
  Parseval.lean gained imports of Calculus/{HomExt,Continuity,GradInner} (those import only Defs, so no cycle).
  Snapshot-compile-stage-compare checkpoint committed as `d04d1f1` (includes the expansion body, whose worker had not
  yet reported).

- Iteration 33 (08:47): glue sweep 9/37. New: jacobiform-zero-clm-bilin-vanish (all 9 listed children used, incl. the
  iteration-24 gradinner-self edge). shiftedjacobiform-zero-sub-clm-expand reported (in `d04d1f1`): uses 6 of its 7 listed
  children — integrable-sphere-of-continuouson-density unused (ADVISORY: surplus edge; that leaf stays reachable through
  other parents). Diff: only `sorry` lines removed, no added sorry/axiom.

- Iteration 34 (08:51): glue sweep 12/37 bodies sorry-free. JacobiForm.lean COMPLETE (4/4: invariance, expand,
  bilin-vanish, comp-self — comp-self uses all 3 children). firstharmonic-residual-moments GLUED (5 of 6 listed children;
  gradinner-self unused — ADVISORY surplus edge). main_n4 body written from the hint (statement unchanged), worker not yet
  reported, left out of this checkpoint. Checkpoint: JacobiForm.lean + RoundHarmonics.lean snapshot-compiled (exit 0).

- Iteration 35 (08:55): glue sweep 14/37. main-n4 GLUED from its two children (+ the homogeneity field of
  IsStableTangentMap). The worker REORDERED Statement.lean so link_of_homogeneous and link_classification_d3 precede
  main_n4 (Lean forbids forward references); all three docstrings + statements verified byte-identical to HEAD (only order
  and the main_n4 body changed; frozen content untouched). sum-integral-normsq-linktestfield-orthonormalbasis GLUED (all 6
  listed children). Checkpoint: Statement.lean + EqAll.lean snapshot-compiled (exit 0).

- Iteration 36 (09:04): glue sweep 16/37. Verified: harmoniccomponentsq-zero-eq-zero (all 4 children) and
  firstharmonic-projection (all 6 children). Checkpoint: RoundHarmonics.lean (exit 0). Parseval.lean waits for the
  harmoniccomponentsq-one-eq-zero report.

- Iteration 37 (09:08): glue sweep 17/37. Verified: harmoniccomponentsq-one-eq-zero (all 3 children, reported);
  sphericalharmonic-orthogonal verified by the orchestrator BEFORE its report, from the proof body: it cites exactly its two
  listed children (harmonicPoly_integral_orthogonal, inner_eq_integral_of_aeeq). Checkpoint: Parseval.lean (exit 0) with
  the degree-0 and degree-1 component nodes and distinct-degree orthogonality.

- Iteration 38 (09:15): glue sweep 20/37. Verified: shiftedjacobiform-zero-linktestfield-unit (all 9 children),
  firstharmonic-inner-residual-zero (all 3) — RoundHarmonics.lean COMPLETE (4/4). link_of_homogeneous body written in
  Statement.lean (Hardy test fields, stability, limit c ↓ h; two private arithmetic helpers with real proofs; seven new
  imports from lower layers), worker not yet reported. Checkpoint: EqAll.lean + RoundHarmonics.lean (exit 0).

- Iteration 39 (09:19): glue sweep 22/37. Statement.lean COMPLETE: link-of-homogeneous (all 6 children, reported)
  and link-classification-d3 (all 5 children, verified by the orchestrator from the body before its report). All three
  frozen statements byte-identical to HEAD; Statement.lean elaborates with ZERO sorry warnings (the headline chain carries
  sorryAx only through leaves in other files). Seven imports added (Defs/Calculus/Analysis/Link layers; only the root
  aggregate imports Statement.lean, so no cycle). Checkpoint committed.

- Iteration 40 (09:23): glue sweep 23/37. sphericalharmonic-dense verified (all 3 children). Checkpoint: Parseval.lean.
  SESSION PAUSED (usage limit). The sweep `wf_12930faf-184` may still be running; its edits land on disk uncommitted.

- Iteration 41 (12:30): STAGE G COMPLETE. Sweep `wf_12930faf-184` returned 37/37 GLUED (no BLOCKED / LEAF /
  SIGNATURE-DEFECT). Orchestrator verification: (a) `checkChildren.sh` — every glue body cites only its BLUEPRINT children
  (unused edges = instances resolved implicitly + the two logged surplus edges); (b) diff: only `sorry` lines removed, no
  added sorry/axiom; (c) fresh `lake build HarmonicMap`: 6308 jobs, 0 errors, 0 warnings besides 73 `sorry` (13 style
  warnings from the glue fixed: show→change, wrapped lines; both maxHeartbeats overrides removed as unnecessary);
  (d) `sorryVsLeaves.sh`: the 73 sorry declarations are exactly the 73 leaf nodes; (e) `reachFromHeadline.lean`:
  all 112 nodes lie in the transitive closure of constants used by main_n4 compiled proof term (import all +
  allowOpaque). gc YES + ds YES recorded on all 37 non-leaves. Committed `61aacf3`. Final whole-tree D.3a on the final
  structure launched: `wf_e6ab5645-3c0` (7 batches, 37 nodes). Note: Statement.lean module docstring still says "All
  proofs are sorry at this stage" (frozen file; left for the user).

- Iteration 42 (12:45): FINAL WHOLE-TREE D.3a `wf_e6ab5645-3c0` COMPLETE (7 batches, all 37 non-leaves, 7/7 agents,
  0 errors): blockingCount 0; 35 PASS/NONE, 2 ADVISORY (both redundant-child, already logged: the
  integrable-sphere-of-continuouson-density edge on shiftedjacobiform-zero-sub-clm-expand and the gradinner-self edge on
  firstharmonic-residual-moments; kept, removing them would re-dirty two glued nodes for no mathematical gain).
  STAGE E GATES (re-run after the last edit, all pass): statuses only infra/leaf/pending (2/73/37); cv YES on both infra;
  ds YES + gc YES on all 37 non-leaves; ac YES on all 73 leaves and all 37 non-leaves; graph audit 112 nodes, 0 problems
  (bilateral links, no orphan, no cycle, depth 10 from main-n4); D.5 coverage complete; `lake build HarmonicMap` EXIT 0,
  6308 jobs, 0 errors, 0 warnings besides 73 `sorry`; `sorryVsLeaves.sh` 73 = 73; `verifyGlue.sh` 37 GLUED, 0 sorry;
  `reachFromHeadline.lean` 170 constants, every node decl and both ported citations reached. Convergence: rounds 3 and 4
  zero BLOCKING on every node changed since round 2; glue sweep 37/37 with no signature change; final D.3a zero BLOCKING
  after the last fix. Phase 1 COMPLETE.

## Second headline: `main_n5` (n = 5, k = 4)

### 2026-12-16 — iteration 1 (Stage A done, Stage B launched)

- Branch `n5-statements` (user decision: keep the branch). Headline `main_n5` and `link_classification_d4` are declared and
  frozen in `HarmonicMap/Statement.lean` (commit `036bd4e`), both `sorry`; build green. `link_of_homogeneous` is proved for
  every d. Conventions: unchanged (BLUEPRINT.md, "Pinned conventions").
- Scratch checks before this phase: `link_of_homogeneous 4 4` has exactly the hypothesis type of `link_classification_d4`;
  `6(c − s) ≤ E − 4c` and `0 ≤ 9c − 2E` follow from existing nodes at d = k = 4.
- Stage B launched: Workflow run `wf_0a48a193-09b` (task `w6bm263n3`), 3 independent decomposers for each of
  link-classification-d4, eq:conformal, eq:stress, then one reconciler per target. Concurrency 5 (16 GB machine).

- Orchestrator candidate (independent of the Stage B agents), compiled in scratch with zero errors and saved as
  `.blueprint/hints/n5_candidate_orchestrator.lean`: defs `conformalField`, `shiftedJacobiBilin`; general-(d,k) children for
  eq:conformal (first form all d, second form d ≠ 2), eq:stress (arbitrary direction a), Cauchy–Schwarz for H on finite
  families, summed stress, weighted Cauchy–Schwarz; glue of `energy_le_four_c_d4` and `link_classification_d4` written and
  compiled from those children. The directions a = Aᵗ b_α replace the paper's singular bases. The final polynomial
  inequality is fully proved (`.blueprint/hints/energy_defect_polynomial_d4.lean`).

### 2026-12-16 — iteration 2 (orchestrator candidate completed while Stage B runs)

- Lower half of the orchestrator candidate compiled in scratch (`.blueprint/hints/n5_candidate_orchestrator_lower.lean`): glue
  written for the linearized equation of Z_a, both forms of eq:conformal, both forms of eq:stress (Green's identity
  only, no tensor divergence theorem), Cauchy–Schwarz for H on finite families, Σ‖Aᵗb_α‖² = (d+1)s. The remaining
  leaves are single facts: Δ product rule, Δ‖x‖, Δ∂_a = ∂_aΔ, Euler for ∂_a U, homogeneity/smoothness of Z_a, harmonicity off 0,
  smoothness of |∇u|², four pointwise gradInner identities, the weighted first moment, the expansion of H along a line.
- The external clones listed in REUSE.md (§2) are no longer on disk; DG `laplacian_fderiv` / `laplacian_fun_smul`
  must be re-fetched or proved directly in /fill.

- Iteration 3: the remaining composites of the candidate compiled too (summed stress, ∫|∇u|²⟨u,v⟩ = d·s, weighted
  Cauchy–Schwarz on the sphere, (d·s)² ≤ E∫|∇u|²|v|²); same hint file. One scratch run failed on an unreadable .olean (memory
  pressure with five agents compiling) and passed on retry with one thread.

- Iteration 6 (20:25): Stage B 2/9 returned, both for eq:conformal. Both agree with the orchestrator candidate (constant
  h − d + 2, linearized equation with d − 2, second form excludes exactly d = 2). Orchestrator decisions: hypothesis `d ≠ 2`
  (minimal), and a public def `shiftedJacobiBilin` (the earlier n = 4 advice against it applied when only the diagonal was
  used; pr:low d = 4, pr:five, pr:high, pr:self all use H(V,W) off the diagonal).

- Iteration 9 (20:34): Stage B 3/9. eq:stress #1 found the same Green-only route independently (same constants, checked on
  u = id). Adopted from it: ⟨x,a⟩Z_a(x) is already degree 0, so one pointwise identity `gradInner_inner_smul_conformalField`
  replaces three; with ∫D(homExt g)a = d∫⟨ξ,a⟩g applied to g = ⟨x,a⟩|∇u|² the Laplacian of ⟨x,a⟩² is not needed.
  Draft final files (signatures, some glue) are being written under the session scratchpad `orch/files/HarmonicMap/`:
  Defs/{ConformalField,JacobiBilin}, Calculus/{Laplacian,ConformalField}, Sphere/FirstMoment; next Link/{JacobiBilin,Conformal,
  Stress,LowD4}. They move into the project after the reconcilers return (Stage C).

(withheld note, 20:49) Draft final files with all glue compile merged: `orch/glued/HarmonicMap/**`, `orch/Merged2.lean`. 14 leaves: laplacian_fun_smul,
laplacian_norm, laplacian_fderiv_apply, contDiffOn_gradNormSq, isHarmonicMapOn_homExt_compl_zero, conformalField_smul, contDiffOn_conformalField,
fderiv_conformalField_apply_self, gradInner_homExt_inner_right, gradInner_inner_smul_conformalField, fderiv_homExt_inner_mul_gradNormSq,
shiftedJacobiForm_add_smul, inner_conformalField_eq_zero, energy_le_of_pairing_d4 (proof in hand: orch/hints).

(withheld note, 21:01) Route of eq:stress (1). stress #2 (independent) uses the ambient stress tensor plus a new sphere divergence theorem and
claims a Green-only route is impossible; its evidence is four pairings built from u and φ = ⟨·,a⟩ only. The adopted pairing is
(u, φ Z_a), which contains du and is not on that list; stress #1 found the same pairing. Rechecked by hand: both pointwise leaves, and
∫|Z_a|² = −½∫φ ∂_a|∇U|² on U = x/|x| (both sides |a|² d/(d+1)). Decision: Green-only route; no linkStressField, no divergence theorem.
link-d4: #1 and #2 (both independent) agree with the orchestrator's tree; 3 independent versions.

### 2026-12-16 — Stage B closed, Stages C and G on disk

- Independence audit (20:41, from the agents' transcripts): link-d4 #3 read and copied the orchestrator's draft, then saved
  inside the repository; not counted. The drafts were moved out of the repository until the last decomposer returned (21:08).
  Independent versions: eq:conformal 3, eq:stress 3, link-classification-d4 2 + orchestrator.
- Reconciler link-d4: same tree; adopted from it the Cauchy–Schwarz lemma at an arbitrary shift. Reconcilers conformal and
  stress still running; their outputs are a cross-check only (all three versions of each target were compared by hand).
- Materialized: Defs/{ConformalField,JacobiBilin}, Calculus/{Laplacian,ConformalField}, Sphere/FirstMoment,
  Link/{JacobiBilin,Conformal,Stress,LowFour}, one leaf in Calculus/Harmonic, bodies of link_classification_d4 and main_n5.
  First real build caught three imports hidden by the merged scratch (GradInner, Adjoint, QuadraticDiscriminant).
- Glue of all 24 non-leaves written by the orchestrator and compiled in place. `lake build` green, 14 sorry = 14 leaves
  (`sorryVsLeaves.sh`); `graphcheck.sh` 150 nodes, no problem; `sigSweep.sh 036bd4e`: no header changed or removed;
  `#print axioms`: standard axioms plus sorryAx only, main_n4 clean.

- Commits `34c9076` (Lean files), `c395029` (proof tree). Audit launched: run `wf_70586c11-e49` (12 tasks, concurrency 4).

- 21:29: all Stage B agents done (12/12). Reconcilers conformal and stress endorse the tree on disk; the stress reconciler
  independently rejects the "Green route is impossible" claim of stress #2 (the pairing (u, ⟨x,a⟩Z_a) was never tested there).
  Both saw the files already on disk, so this is a check, not an independent derivation.
- Audit so far: adv-calculus, adv-conformal, adv-field: 18 nodes PASS, 0 BLOCKING, 0 ADVISORY.

- 21:50: audit round 1 complete (run `wf_70586c11-e49`, 12 tasks): 96 verdicts, all PASS, 0 BLOCKING, 0 ADVISORY, 39 of them with a
  Lean run. Coverage: adversarial on all 38 new nodes; degeneracy on all 14 leaves and the critical non-leaves; citation on 17 reused
  nodes (the other reused nodes are matched by the compiled glue itself); completeness on 12 non-leaves. The completeness auditor
  compiled its own proof of energy_le_of_pairing_d4. No statement changed, so this round is the convergence round.

- 22:02: exit gates, all run after the last Lean edit: rebuild of every project module from scratch EXIT 0 (6348 jobs, 14 warnings, all
  `sorry`); `sorryVsLeaves.sh` 14 = 14; `graphcheck.sh` 150 nodes, no problem; `sigSweep.sh 036bd4e` no header changed or removed;
  `reachFromHeadline.lean` (now for both headlines) 38 of 38 new nodes in the compiled proof term of main_n5; `#print axioms` standard
  axioms plus sorryAx, main_n4 and link_of_homogeneous clean; no native_decide / axiom / admit. Phase 1 COMPLETE for main_n5.

## Third headline: `main_n6` (n = 6, k = 5)

### 2026-12-17 — Phase 1

- Stage A: `main_n6` and `link_classification_d5` are frozen in `HarmonicMap/Statement.lean` (commit `58c45c8`). Conventions unchanged.
- Stage B: run `wf_0b1faa3a-14c`, three independent decompositions of `link_classification_d5` and three of lem:moment. No MATH CHOICE. All
  found the same interface (a finite list of real inequalities) and confirmed every constant by hand. Observations used: lem:moment needs no
  harmonicity; ν should be avoided. One agent reported a dropped cross term in main.tex l.632; checked by the orchestrator: the bound
  (11/(24·9) + 1/33) f_q already contains it by Cauchy–Schwarz with the weights 9 and 33, so the paper is correct there.
- Box check experiments (scratch, natively compiled): paper's test in ℕ arithmetic 10482 boxes; last test with the actual K 5007; affine
  quantities at both ends 4429; N₀H₀ at the left end 4098; split weights 5,5,3 about 3400. Final form 3446 boxes, depth 25. One pass only does
  not terminate. Kernel: about 0.05 s per tested box, no axioms beyond the standard ones; pieces of at most 70 boxes keep the peak at 1.4 GB
  (pieces of 250 boxes needed 3.9 GB and one parallel build ran out of memory).
- Stage C: signatures in final files, commit `ace4147` (65 `sorry`s, all top-level glue compiled).
- Stage D: run `wf_8ce4f6d7-bb2`, 11 tasks, concurrency 4. Ten returned 118 verdicts, all PASS, 0 BLOCKING, 0 ADVISORY (five with a Lean run).
  The task on `FiveSphereData` was stopped by the provider's content filter before returning; a new agent with a plain field-by-field
  comparison request was used instead: 19 of 19 fields and `gramCoeff` agree with main.tex, the point r = 0, σ = 1, a = t = 5/6 satisfies all.
- Stage G: glue written by the orchestrator. Commit `a9bebc4`: all of `HarmonicMap/FiveSphere/` proved (`FiveSphereData.r_nonpos` has only the
  standard axioms). Commit `8ec2b52`: ladder estimates, energy identity, moment lemmas, link-level glue. 24 `sorry`s = 24 leaves.
- The only statement changed after the audit is `HarmonicLadder.down_one_le` (an unused hypothesis dropped; it is proved).
- Scratch lesson: file names that differ only in case overwrite each other on this machine (one proof had to be recovered from the log).
- Exit gates (after the last Lean edit): rebuild of all project modules from scratch EXIT 0 (6414 jobs), 24 warnings, all `sorry`;
  `sorryVsLeaves.sh` 24 = 24; `graphcheck.sh` 318 nodes, no problem; every new node is reachable from `main_n6` (the tree is generated from its compiled
  proof); no unused new lemma; frozen statements unchanged (`sigSweep.sh 58c45c8`); axioms: standard three plus sorryAx for main_n6, standard three only
  for `FiveSphereData.r_nonpos`, `FiveBox.clear_root` and the ladder estimates; no native_decide / axiom / implemented_by / admit. Phase 1 COMPLETE.

## Strain inequality, main.tex II.A.2 (Headline 4)

### 2026-12-22/23 — Phase 1

- Stage A: `strain_inequality` was already on disk (`HarmonicMap/SixSphere/Strain.lean`); its statement is unchanged. Conventions unchanged.
- Stage B: run `wf_165b5d85-d55`, two blind decompositions (vector-field route; the paper's route) and two reuse searches. Both: TRUE_AS_STATED, all
  coefficients re-derived. No MATH CHOICE. The orchestrator's version replaces ΔQ by the weak equation of Z_i, and dominated convergence by an O(ε) bound.
- Numerical tests before any proof (Mathlib-free Lean, `Num2.lean` in the scratch folder): trace-free inequality sharp for d = 2, 3, 6; tensor identity error 0;
  density inequality min slack > 0 on 200,000 samples; quartics 4.7476 ≤ 4.80 and 7.6425 ≤ 7.74; D₀A ≤ .977, .969.
- Stage C/G: signatures in final files and all glue written by the orchestrator. `lake build` green (6478 jobs), 34 `sorry` in the repository, 15 of them in
  this tree = 15 leaves. Commits `587e84e` (Lean), `31bbb54` (tree).
- Checks: `sigSweep.sh 877c543` no CHANGED or REMOVED; `git diff 877c543 -- 'HarmonicMap/Defs/SixSphere*.lean'` empty; `graphcheck.sh` 368 nodes, no problem;
  `strain_inequality`: standard axioms plus sorryAx; main_n4, main_n5, main_n6 clean.
- Stage D: run `wf_94b637a2-b53` (4 tasks, concurrency 3) launched.

- 2026-12-23 01:19: run `wf_94b637a2-b53` complete: 29 verdicts, all PASS (15 leaves, 14 non-leaves). Exact rational arithmetic for the tensor identity; the constant
  1/2 − 1/d is sharp; quartics max 4.7476 and 7.6425; `strain_density_le` tight as ε → 0; at the linear isometry the Bochner identity reads 0 = 36 − 30 − 6.
- 01:31: run `wf_dd9bca32-175` complete: completeness 15 PASS, citation 11 PASS (one compiled test file). No omission, no orphan. Remark applied: the conformal-field
  lemma is proved for every d, not only for n = 5 (wording in BLUEPRINT.md and PART2_PLAN.md). No Lean file changed after the audits, so this is the convergence round.
- Exit gates (Lean files unchanged since commit `587e84e`): `lake build` EXIT 0 (6478 jobs), 34 warnings, all `sorry`; the 15 leaves are exactly the `sorry`s of the
  strain files; `graphcheck.sh` 368 nodes, no problem; `sigSweep.sh 877c543` no CHANGED or REMOVED; frozen `Defs/SixSphere*.lean` unchanged; `main_n4`, `main_n5`,
  `main_n6` standard axioms only; no native_decide, axiom or admit. Commits `587e84e`, `31bbb54`, `3b69e57`. Phase 1 COMPLETE.

- 2026-12-23: the 15 leaves are proved (commits `b089aa7` to `b6dd169`); details in FILL.md.

## Array formulas, main.tex II.A.1 (Headline 5), 2026-12-23

- Run `wf_187a877b-4fd`: two blind decompositions and two reuse searches. Both decompositions confirm `reducedTrace_eq` and all coefficients; nothing to port.
- Exact tests in rational arithmetic of (E.A1)–(E.A4) before anything was written to the repository.
- Skeleton in commits `404588a` and `26c2cf8`, with 16 leaves; audit run `wf_f7019238-478`: 54 verdicts, all PASS.
- The 16 leaves were proved while the audit ran, as tests of the statements, and installed after it; statements unchanged (102 declarations compared). Commit `6a1084e`.

## Projection bounds, main.tex II.A.3 (Headline 6), 2026-12-23

- Proved in scratch and installed in one commit (`628ea66`), statement unchanged. Runs `wf_0bcf31f4-0f7` (blind derivation) and `wf_ead66d8b-640` (review, 0 BLOCKING).

## Initial bounds, main.tex II.1 (Headline 7), 2026-12-23

- Statement unchanged; proved in scratch and installed in the commits `b7e310e` and `40fe05f`.
- Run `wf_60b87af9-096`: the independent derivation found no error and no missing hypothesis. Its two proof tasks did not finish: the numerical part was stopped at the start by
  an automated filter (a false alarm), and the Hessian estimate was stopped by the orchestrator because the worker's last edits had not been applied (it called the `python`
  stub of this machine). Both parts were completed by the orchestrator; the Hessian part uses the worker's lemmas.
- Run `wf_d859a5da-57c`: review of the installed proof, 18 verdicts, 0 BLOCKING.

## RESUME POINTER

Branch `n7-high`. Goal: all of Part II (`pr:high`), chapter by chapter, without stopping. Finished with the axioms `propext`, `Classical.choice`, `Quot.sound` only: II.A.1, II.A.2, II.A.3,
II.B.1, II.B.4, II.B.5, II.C.2, II.1, II.2, II.7, the converse `radial_isometry_satisfies_hypotheses` and the glue `main_n7_high`. II.3, II.4 and II.5 are proved from the statements of II.B.2, II.B.3 and II.C.1. 5 `sorry`s remain,
all chapter lemmas in `HarmonicMap/SixSphere/`: II.B.2, II.B.3 (only (E.PE) is open; the assembly is `ExteriorProducts` in `.blueprint/part2/wip/`), II.C.1 (only the reverse Hölder inequality `lengthChi_le` is open), II.6, II.D. The
proof of II.D is complete in `.blueprint/part2/wip/` (`LastTests`) up to `third_harmonic_core` and the coupling lemmas of II.B.2. The detailed plans are in `.blueprint/part2/`; finished modules that are not yet installed are in
`.blueprint/part2/wip/`, the unfinished pieces with a README in `.blueprint/part2/wip/open/` (module prefix `P2`; delete the folder when everything is installed). The independent review of II.B.4 was stopped and must be repeated.
