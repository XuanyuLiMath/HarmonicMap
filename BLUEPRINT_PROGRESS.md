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

## RESUME POINTER

Stage C COMPLETE (112 nodes; `4d963ca`). Stage D round 1 in flight in two runs:
`wf_41061b4c-10a` (77 tasks over the 108 earlier nodes; in flight) and `wf_8303fcd0-290` (DONE, 0 BLOCKING; 7 tasks over the 4 nodes added by
waves 6b/7a + Parseval-subtree completeness). Main run so far: 22/77 returned, 0 BLOCKING. DIRTY for round 2 (D.2):
firstharmonic-projection, firstharmonic-residual-moments (child list changed); septestfield-admissible (D.3/D.3b),
link-of-homogeneous (D.2/D.3/D.3b), sphere-integral-laplacian-zero (D.2) after the 07:35 fixes — round 2 LAUNCHED as
`wf_c1354be7-6dd` (4 tasks) while the main run finishes (73/77 at 07:40). Record verdicts with
`awk -v node=ID -v field=ds|ac|cv|gc -v val="YES (date r1)" -f .blueprint/setaudit.awk`.
Next: when each run returns → read `blocking` from the result (or `grep '"type":"result"'` in
`~/.claude/projects/D--27621-lean-HarmonicMap/6d0d2482-…/subagents/workflows/<run>/journal.jsonl`), verify each witness
on disk (re-run the auditor's scratch if given), apply fixes (tighten signatures / add nodes, update call sites, build),
record verdicts in the BLUEPRINT.md audit fields (`ds`/`ac`/`cv`), apply cheap ADVISORY items (citation line numbers),
commit; then D′: re-audit changed nodes + consumers (`genTasks.ps1 -Only <ids>`, compact to id-only tasks, Workflow
`.blueprint/stageD.js`) until a round has zero BLOCKING. Then Stage G (`pwsh .blueprint/genGlue.ps1 -Out
<scratch>/wf/glue.json`; Workflow `.blueprint/stageG.js`) → Stage E.
Graph check: `tr -d '\r' < BLUEPRINT.md | awk -f .blueprint/graph.awk`; parent repairs via `.blueprint/fixparents.awk`.
