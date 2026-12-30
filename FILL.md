# FILL — genuine-math leaves of the main_n4 blueprint

Phase 2 ledger. Source of truth for the leaf set: `BLUEPRINT.md` (`status: leaf` nodes); signatures live on disk at
each `decl`. Started 2026-12-14 from commit `a323a35` (Phase 1 complete, build green, 73 sorry = 73 leaves).

## Pre-flight (2026-12-14)

- `BLUEPRINT.md` reports Phase 1 complete (Stage E gates all passed; every non-leaf glue-compiled YES).
- `git status` clean. `lake build HarmonicMap`: 6308 jobs, 0 errors, 0 warnings besides 73 `sorry`.
- Sorry sweep (`:= sorry|by sorry| sorry$|^\s*sorry\s*$`): 73 matches, each the body of a `leaf` node.
  Out-of-scope baseline: NONE. No sorry inside a non-leaf body.

## Dispatch policy for this run

- One fill agent per leaf (`lean-worker`), ANTI-DEFER CONTRACT verbatim, then an independent read-only verify
  (`lean-refuter`); a FAIL gets one continuation, a second FAIL is reverted to `sorry` and re-dispatched in the next wave.
- Same file → sequential (leaves of a file in declaration order); files run in parallel, **at most 5 chains at once**.
  Deviation from the 30-agent minimum: this 16 GB machine runs out of memory beyond ~5 concurrent Lean processes
  (recorded memory note); every leaf is queued in one workflow, the cap only limits how many run at once.
- Workers never run `lake build` (concurrent olean writes; Windows file locks); they elaborate a scratch copy with
  `lake env lean` and the lakefile options passed as `-D` flags (linters active). The orchestrator runs the full build
  between waves.
- Commits: per FILE when its chain finishes (leaves of one file are filled in sequence, so the file is only stable at
  chain end); each commit message names the leaves it proves. SHAs below.
- Frozen-signature gate (mechanical, orchestrator): every declaration header of the file identical to HEAD; only
  private helpers / imports added; no new sorry/admit/axiom/native_decide/class. This also rules out packaging.
- Port sources (Apache-2.0, attribution header required): TauCeti snapshot files in the session scratchpad
  (`pr_survey/ext/tcfiles`), DG / lean-spherical / pharmonicpoly / spherical-kissing clones (`ext_survey/clones`).

## Leaves (73) — id · decl · sorry line at start · status · attempts

| id | decl (file:line) | name | status | attempts |
|---|---|---|---|---|
| homext-eqon-of-homogeneous | HarmonicMap/Calculus/HomExt.lean:25 | HarmonicMap.homExt_eqOn_of_homogeneous | proven | 1 |
| isharmonicmapon-congr-open | HarmonicMap/Calculus/Harmonic.lean:21 | HarmonicMap.isHarmonicMapOn_congr_of_eqOn_isOpen | proven | 1 |
| radialhardy-weighted-port | HarmonicMap/Port/RadialHardySharp.lean:36 | HarmonicMap.exists_smooth_radialHardy_weighted_lt | proven | 1 |
| radialhardy-sharp-low | HarmonicMap/Analysis/RadialHardy.lean:30 | HarmonicMap.exists_radialHardy_sharp_of_lt_two | proven | 1 |
| septestfield-admissible | HarmonicMap/Link/RadialTest.lean:29 | HarmonicMap.sepTestField_isAdmissibleVariation | proven | 1 |
| gradnormsq-eqon-homext | HarmonicMap/Calculus/HomExt.lean:83 | HarmonicMap.gradNormSq_eqOn_homExt_of_homogeneous | proven | 1 |
| integral-tosphere-smul-spheremeasure | HarmonicMap/Sphere/Measure.lean:70 | HarmonicMap.integral_toSphere_eq_real_smul_sphereMeasure | proven | 1 |
| integrable-septestfield-radial-term | HarmonicMap/Link/Separation.lean:74 | HarmonicMap.integrable_sepTestField_radialTerm | proven | 1 |
| integrable-septestfield-angular-term | HarmonicMap/Link/Separation.lean:87 | HarmonicMap.integrable_sepTestField_angularTerm | proven | 1 |
| shifted-jacobi-hshift | HarmonicMap/Link/JacobiForm.lean:31 | HarmonicMap.shiftedJacobiForm_hShift_eq | proven | 1 |
| gradnormsq-smul-apply | HarmonicMap/Calculus/GradInner.lean:57 | HarmonicMap.gradNormSq_smul_apply | proven | 1 |
| gradient-comp-norm | HarmonicMap/Calculus/GradInner.lean:64 | HarmonicMap.gradient_comp_norm | proven | 1 |
| fderiv-homext-radial-zero | HarmonicMap/Calculus/HomExt.lean:32 | HarmonicMap.fderiv_homExt_apply_self_eq_zero | proven | 1 |
| gradnormsq-homext-smul | HarmonicMap/Calculus/HomExt.lean:40 | HarmonicMap.gradNormSq_homExt_smul | proven | 1 |
| defect-pos | HarmonicMap/Link/Defect.lean:25 | HarmonicMap.defect_pos | proven | 1 |
| sphere-integral-normsq-one | HarmonicMap/Sphere/Measure.lean:61 | HarmonicMap.sphere_integral_normSq_one | proven | 1 |
| vanish-of-integral-normsq-zero | HarmonicMap/Sphere/Measure.lean:30 | HarmonicMap.vanish_of_integral_normSq_zero | proven | 1 |
| contdiffon-homext-of-contdiffon | HarmonicMap/Calculus/HomExt.lean:47 | HarmonicMap.contDiffOn_homExt_of_contDiffOn | proven | 1 |
| linktestfield-islinkvariation | HarmonicMap/Link/EqAll.lean:32 | HarmonicMap.linkTestField_isLinkVariation | proven | 1 |
| gradnormsq-sub | HarmonicMap/Calculus/GradInner.lean:77 | HarmonicMap.gradNormSq_sub | proven | 1 |
| contdiffon-homext-clm-comp | HarmonicMap/Calculus/HomExt.lean:98 | HarmonicMap.contDiffOn_homExt_CLM_comp | proven | 1 |
| laplacian-homext-clm-comp-link | HarmonicMap/Link/JacobiForm.lean:42 | HarmonicMap.laplacian_homExt_CLM_comp_link | proven | 1 |
| contdiffon-homext-proj | HarmonicMap/Link/EqAll.lean:79 | HarmonicMap.contDiffOn_homExt_proj | proven | 1 |
| gradnormsq-homext-proj | HarmonicMap/Link/EqAll.lean:90 | HarmonicMap.gradNormSq_homExt_proj | proven | 1 |
| normsq-proj-unit | HarmonicMap/Link/EqAll.lean:99 | HarmonicMap.normSq_proj_unit | proven | 1 |
| sum-integral-gradnormsq-mul-inner-sq-orthonormalbasis | HarmonicMap/Link/EqAll.lean:214 | HarmonicMap.sum_integral_gradNormSq_mul_inner_sq_orthonormalBasis | proven | 1 |
| sum-normsq-linktestfield-pointwise | HarmonicMap/Link/EqAll.lean:251 | HarmonicMap.sum_normSq_linkTestField_pointwise | proven | 1 |
| integral-inner-sphereaverage | HarmonicMap/Link/EqAll.lean:259 | HarmonicMap.integral_inner_sphereAverage | proven | 1 |
| sphere-inner-average-sq-le | HarmonicMap/Link/EqAll.lean:389 | HarmonicMap.sphere_integral_inner_average_sq_le | proven | 1 |
| integrable-sphere-of-continuous | HarmonicMap/Sphere/Measure.lean:37 | HarmonicMap.integrable_sphere_of_continuous | proven | 1 |
| gradnormsq-const-add | HarmonicMap/Calculus/GradInner.lean:28 | HarmonicMap.gradNormSq_const_add | proven | 1 |
| gradinner-self | HarmonicMap/Calculus/GradInner.lean:22 | HarmonicMap.gradInner_self | proven | 1 |
| integrable-sphere-of-continuouson-density | HarmonicMap/Sphere/Measure.lean:46 | HarmonicMap.integrable_sphere_of_continuousOn | proven | 1 |
| isprobability-spheremeasure | HarmonicMap/Sphere/Measure.lean:22 | HarmonicMap.isProbabilityMeasure_sphereMeasure | proven | 1 |
| sphere-inner-mean-zero | HarmonicMap/Sphere/Moments.lean:23 | HarmonicMap.sphere_inner_mean_zero | proven | 1 |
| sphere-inner-moment | HarmonicMap/Sphere/Moments.lean:30 | HarmonicMap.sphere_inner_moment | proven | 1 |
| firstharmonic-apply | HarmonicMap/Sphere/RoundHarmonics.lean:32 | HarmonicMap.firstHarmonic_apply | proven (signature + [BorelSpace E]) | 1 |
| continuous-sphere-restrict | HarmonicMap/Calculus/HomExt.lean:76 | HarmonicMap.continuous_sphere_restrict | proven | 1 |
| gradnormsq-add | HarmonicMap/Calculus/GradInner.lean:35 | HarmonicMap.gradNormSq_add | proven | 1 |
| laplacian-homext-linear | HarmonicMap/Sphere/RoundHarmonics.lean:39 | HarmonicMap.laplacian_homExt_linear | proven | 1 |
| spherical-harmonic-finitedimensional | HarmonicMap/Defs/Harmonics.lean:50 | HarmonicMap.sphericalHarmonic.instFiniteDimensional | proven | 1 |
| memlp-sphere-of-continuouson | HarmonicMap/Sphere/Measure.lean:54 | HarmonicMap.memLp_sphere_of_continuousOn_homExt | proven | 1 |
| evalpoly-homogeneous-zero-const | HarmonicMap/Sphere/RoundHarmonics.lean:408 | HarmonicMap.evalPoly_homogeneous_zero_const | proven | 1 |
| evalpoly-homogeneous-one-linear | HarmonicMap/Sphere/RoundHarmonics.lean:415 | HarmonicMap.evalPoly_homogeneous_one_linear | proven | 1 |
| inner-eq-integral-of-aeeq | HarmonicMap/Analysis/L2Parseval.lean:57 | HarmonicMap.inner_eq_integral_of_aeeq | proven | 1 |
| sphericaleigenvalue-eq-imp | HarmonicMap/Sphere/Parseval.lean:35 | HarmonicMap.sphericalEigenvalue_eq_imp | proven | 1 |
| sphere-restrict-separates-points | HarmonicMap/Sphere/Parseval.lean:166 | HarmonicMap.sphereRestrict_range_separatesPoints | proven | 1 |
| sphere-restrict-tolp-mem-isup | HarmonicMap/Sphere/Parseval.lean:174 | HarmonicMap.sphereRestrict_toLp_mem_iSup | proven | 1 |
| norm-sq-tolp-integral | HarmonicMap/Analysis/L2Parseval.lean:27 | HarmonicMap.norm_sq_toLp_eq_integral | proven | 1 |
| hassum-norm-sq-orthogonalprojection | HarmonicMap/Analysis/L2Parseval.lean:37 | HarmonicMap.hasSum_norm_sq_orthogonalProjectionOnto | proven | 1 |
| continuouson-homext-of-continuouson | HarmonicMap/Calculus/HomExt.lean:90 | HarmonicMap.continuousOn_homExt_of_continuousOn | proven | 1 |
| hassum-inner-orthogonalprojection | HarmonicMap/Analysis/L2Parseval.lean:49 | HarmonicMap.hasSum_inner_orthogonalProjectionOnto | proven | 1 |
| sphericalharmonic-zero-eq-span-one | HarmonicMap/Sphere/Parseval.lean:218 | HarmonicMap.sphericalHarmonic_zero_eq | proven | 1 |
| sphericalharmonic-one-eq-linear | HarmonicMap/Sphere/Parseval.lean:228 | HarmonicMap.sphericalHarmonic_one_eq | proven | 1 |
| harmoniccomponentsq-nonneg | HarmonicMap/Sphere/Parseval.lean:482 | HarmonicMap.harmonicComponentSq_nonneg | proven | 1 |
| sphericaleigenvalue-ge | HarmonicMap/Sphere/Parseval.lean:487 | HarmonicMap.sphericalEigenvalue_ge | proven | 1 |
| gradnormsq-homext-component-sum | HarmonicMap/Calculus/GradInner.lean:45 | HarmonicMap.gradNormSq_homExt_eq_sum_inner | proven | 1 |
| exists-radial-cutoff-pos | HarmonicMap/Sphere/Polar.lean:41 | HarmonicMap.exists_radial_cutoff_pos | proven | 1 |
| wholespace-green-cutoff | HarmonicMap/Sphere/Green.lean:46 | HarmonicMap.wholeSpace_green_cutoff | proven | 1 |
| gradinner-homext-cutoff | HarmonicMap/Sphere/Green.lean:35 | HarmonicMap.gradInner_homExt_cutoff | proven | 1 |
| integral-radial-smul-homogeneous-negtwo | HarmonicMap/Sphere/Polar.lean:35 | HarmonicMap.integral_radial_smul_homogeneousNegTwo | proven | 1 |
| continuouson-gradinner | HarmonicMap/Calculus/Continuity.lean:24 | HarmonicMap.continuousOn_gradInner | proven | 1 |
| continuouson-laplacian-contdiffon | HarmonicMap/Calculus/Continuity.lean:31 | HarmonicMap.continuousOn_laplacian_of_contDiffOn | proven | 1 |
| gradinner-homext-smul | HarmonicMap/Calculus/HomExt.lean:61 | HarmonicMap.gradInner_homExt_homExt_smul | proven | 1 |
| laplacian-homext-smul | HarmonicMap/Calculus/HomExt.lean:68 | HarmonicMap.laplacian_homExt_smul | proven | 1 |
| homext-smul-eq | HarmonicMap/Calculus/HomExt.lean:53 | HarmonicMap.homExt_smul_eq | proven | 1 |
| normsq-apply-of-affine-unit | HarmonicMap/Link/AffineEnergy.lean:26 | HarmonicMap.normSq_apply_of_affine_unit | proven | 1 |
| inner-apply-of-normsq-sphere | HarmonicMap/Link/AffineEnergy.lean:33 | HarmonicMap.inner_apply_of_normSq_sphere | proven | 1 |
| gradnormsq-homext-affine | HarmonicMap/Link/AffineEnergy.lean:42 | HarmonicMap.gradNormSq_homExt_affine | proven | 1 |
| exists-transpose-mul-self-of-isometry | HarmonicMap/LinearAlgebra/Isometry.lean:24 | HarmonicMap.exists_transpose_mul_self_of_isometry | proven | 1 |
| laplacian-homext-harmonic-poly | HarmonicMap/Sphere/RoundHarmonics.lean:401 | HarmonicMap.laplacian_homExt_harmonicPoly | proven | 1 |
| contdiffon-homext-evalpoly | HarmonicMap/Sphere/RoundHarmonics.lean:391 | HarmonicMap.contDiffOn_homExt_evalPoly | proven | 1 |
| gradinner-comm | HarmonicMap/Calculus/GradInner.lean:70 | HarmonicMap.gradInner_comm | proven | 1 |

## Commits

- `c2337b2` Sphere/Measure.lean: 7 leaves (isprobability-spheremeasure … integral-tosphere-smul-spheremeasure).
- `74a0c36` Calculus/GradInner.lean: 8 leaves (gradinner-self … gradnormsq-sub).
- `325156c` Port/RadialHardySharp.lean: 1 leaf (radialhardy-weighted-port, TauCeti port).
- `dca95ae` Calculus/HomExt.lean checkpoint: 6 leaves (homext-eqon-of-homogeneous … gradinner-homext-smul).
- `3a1720b` Link/EqAll.lean checkpoint: 6 leaves (linktestfield-islinkvariation … sum-normsq-linktestfield-pointwise).
- `68957b8` Sphere/Parseval.lean checkpoint: 4 leaves (sphericaleigenvalue-eq-imp … sphericalharmonic-zero-eq-span-one).
- `af322bd` Sphere/Parseval.lean complete: +3 leaves (sphericalharmonic-one-eq-linear, harmoniccomponentsq-nonneg, sphericaleigenvalue-ge).
- `f0f0866` Analysis/L2Parseval.lean: 4 leaves.
- `93f2bd3` Calculus/HomExt.lean complete: +5 leaves (laplacian-homext-smul … contdiffon-homext-clm-comp).
- `5a52b5c` Link/Defect.lean: 1 leaf (defect-pos; agent cut off before reporting, checked by the orchestrator).
- `48f9039` Link/AffineEnergy.lean partial: 2 leaves (normsq-apply-of-affine-unit, inner-apply-of-normsq-sphere).
- `a3582f2` Sphere/Green.lean partial: 1 leaf (gradinner-homext-cutoff).
- `3652c7a` Sphere/RoundHarmonics.lean partial: 1 leaf (firstharmonic-apply, corrected statement).
- `54d53e8` Analysis/RadialHardy.lean: 1 leaf (radialhardy-sharp-low; TauCeti-derived helpers).
- `2fff9c0` Link/Separation.lean: 2 leaves (integrable-septestfield-radial-term, …-angular-term).
- `0a6d53d` Sphere/Polar.lean: 2 leaves (integral-radial-smul-homogeneous-negtwo, exists-radial-cutoff-pos).
- `0142ca4` Sphere/Green.lean complete: +1 leaf (wholespace-green-cutoff).
- `9d71507` Link/EqAll.lean complete: +2 leaves (integral-inner-sphereaverage, sphere-inner-average-sq-le).
- `057811f` Link/JacobiForm.lean: 2 leaves (shifted-jacobi-hshift [TRANSIT], laplacian-homext-clm-comp-link).
- `a2e5d29` Calculus/Continuity.lean: 2 leaves.
- `39973d0` Defs/Harmonics.lean: 1 leaf (the FiniteDimensional instance; definitions untouched).
- `d19f01d` Calculus/Harmonic.lean: 1 leaf.
- `6332e8c` Link/AffineEnergy.lean complete: +1 leaf (gradnormsq-homext-affine; DG-derived helpers).
- `0c0a69c` Sphere/RoundHarmonics.lean complete: +5 leaves (laplacian-homext-linear … evalpoly-homogeneous-one-linear).
- `a614be0` Link/RadialTest.lean: 1 leaf (septestfield-admissible).
- `382a498` Sphere/Moments.lean: 2 leaves (TauCeti-derived isometry invariance).
- `ee303ac` LinearAlgebra/Isometry.lean: 1 leaf.

## Log

- 2026-12-14: inventory built, FILL.md created; wave 1 = all 73 leaves (21 file chains, ≤5 concurrent).
- 2026-12-14: wave 1 launched: workflow `wf_9107dc89-176` (task w8ewem1g0), `.blueprint/fill.js` with `.blueprint/fill-args.json`
  (chain order: HomExt, GradInner, EqAll, Measure, Parseval, Port, RoundHarmonics, Green, RadialHardy, Defect, L2Parseval,
  AffineEnergy, Polar, Separation, JacobiForm, Continuity, Moments, Defs/Harmonics, RadialTest, Harmonic, Isometry).

- 2026-12-14: PAUSED (usage limit). Workflow `wf_9107dc89-176` stopped mid-run. Committed: Sphere/Measure (7),
  Calculus/GradInner (8), Port/RadialHardySharp (1). Verified PASS but uncommitted (files still mid-chain):
  HomExt: homext-eqon-of-homogeneous, fderiv-homext-radial-zero, gradnormsq-homext-smul,
  contdiffon-homext-of-contdiffon, homext-smul-eq, gradinner-homext-smul; EqAll: linktestfield-islinkvariation,
  contdiffon-homext-proj, gradnormsq-homext-proj, normsq-proj-unit, sum-integral-gradnormsq-mul-inner-sq-orthonormalbasis
  (TRANSIT); Parseval: sphericaleigenvalue-eq-imp, sphere-restrict-separates-points, sphere-restrict-tolp-mem-isup
  (TRANSIT), sphericalharmonic-zero-eq-span-one (TRANSIT). In flight when stopped (unverified, possibly partial edits):
  sum-normsq-linktestfield-pointwise (fill returned PROVEN, verify not run) and the then-current leaves of the
  HomExt / Parseval / RoundHarmonics / Green chains.

- 2026-12-14: full `lake build` green (6308 jobs, 41 sorry warnings = 41 pending leaves, no other warning);
  sphere-restrict-tolp-mem-isup now axiom-clean (proven). Two TRANSIT leaves wait on pending leaves (see table).
- 2026-12-14 (resumed): dirty files checked with filecheck.sh — no partial edits (stopped agents had not written);
  the 16 verified leaves committed as checkpoints (dca95ae HomExt 6, 3a1720b EqAll 6, 68957b8 Parseval 4;
  Parseval attribution corrected to "the Tau Ceti contributors"). Resuming `wf_9107dc89-176` from its cache FAILED:
  the cache is positional and the parallel chains interleave differently on replay, so finished verify calls re-ran
  (stopped at once; only read-only verifiers had started, no file changed). Lesson: never resume this workflow
  from cache; relaunch with only the pending leaves. Full `lake build` run to refresh .olean files, then wave 2.
- 2026-12-14: wave 2 launched (`wf_41521708-129`). RESTATEMENT on firstharmonic-apply: arbitrary `[MeasureSpace E]`
  makes the integral identity false (non-Borel σ-algebra); fix = add `[BorelSpace E]`, to be applied when the
  RoundHarmonics chain ends, with the agent's validated proof (scratchpad fill/firstharmonic-apply/probe2.lean).
  Same defect found proactively in shifted-jacobi-hshift: fixed in `4473ef7` before its chain starts.

- 2026-12-14/16: wave 2 (`wf_41521708-129`) ended when the weekly usage limit cut off its remaining agents: the 26
  "FAILED" leaves in its return are agents that never ran or died, NOT rejected proofs. On disk it left three dirty
  files, all clean under filecheck.sh: defect-pos complete (its agent died before reporting), inner-apply-of-normsq-sphere
  complete, gradinner-homext-cutoff complete; committed after the orchestrator read both unverified proofs.
  firstharmonic-apply applied with the corrected statement ([BorelSpace E]). Full `lake build` green: 24 sorry
  warnings = 24 pending leaves, no other warning; both [BorelSpace E] corrections fit their callers.
- 2026-12-16: wave 3 = the 24 pending leaves (args `.blueprint/fill-args-wave3.json`; two leaves carry a pointer to the
  cut-off agents' scratch files).

- 2026-12-16: wave 3 (`wf_3d5f1ab7-d4f`) COMPLETE: 24/24 leaves proven on the first attempt, no FAIL, BLOCKED or
  RESTATEMENT. A first full build crashed (Lean exit 3221226505, toolchain files unreadable) because free commit memory
  was 3.9 GB; with `LEAN_NUM_THREADS=2` it finished: 6330 jobs, 0 errors, 0 warnings. Final audit (Stage 3):
  sorry sweep 0 matches; `.blueprint/axiomsAll.lean`: main_n4 + all 110 node declarations + both ported lemmas
  (113 lines) show exactly [propext, Classical.choice, Quot.sound]; `.blueprint/sigSweep.sh` against the pre-fill commit
  a323a35: only shiftedJacobiForm_hShift_eq and firstHarmonic_apply changed ([BorelSpace E]), no removal, no new public
  declaration (so no packaging). Independent review of all proofs: `wf_1453569e-4a6`.

- 2026-12-16: independent review `wf_1453569e-4a6` (6 lean-auditor groups): 0 BLOCKING, 11 ADVISORY. Headline group:
  main_n4 states main.tex's smooth case n = 4, k = 3 faithfully; hypotheses non-vacuous (x ↦ x/|x| satisfies them,
  stable with equality); nonconstancy is used (defect_pos); no scope restriction along the chain.
  Applied (docstrings only): sphereMeasure (mass-1 claim holds for the canonical volume, zero measure otherwise),
  gradNormSq_sepTestField_apply ("squared gradient norm"), sphere_integral_laplacian_zero (incomplete-target caveat).
  Refuted: the TauCeti citation `map_toSphere` is correct (HaarToSphere.lean:550 of the snapshot).
  Not applied (no effect on correctness): unused hypotheses kept in gradNormSq_homExt_smul, gradInner_homExt_homExt_smul,
  exists_radialHardy_sharp_of_lt_two (frozen interfaces); duplicate log-profile helpers in RadialHardy / RadialHardySharp
  (could move to one shared Port file); no bridge lemma firstHarmonic ↔ sphericalHarmonic d 1; harmonicComponentSq is 0
  off L² by design. Open with the user: a LICENSE file. The repo has none; the copied code is Apache-2.0, which requires
  shipping the license text (and NOTICE entries) once the project is distributed.

# Second headline: main_n5 — leaves of "Headline 2"

Started 2026-12-16 from commit `96b6ffa` (blueprint complete, build green, 14 sorry = 14 leaves, no baseline sorry). Same dispatch
policy and gates as above. Script: `.blueprint/fill.js` with the paths of this session; run `wf_15101313-cbd` (13 leaves, 5 file
chains, one fill agent and one independent verifier per leaf, one correction, file audit at the end of each chain).

| leaf | file | status | commit |
|---|---|---|---|
| laplacian-fun-smul | Calculus/Laplacian | proven | `03b717e` |
| laplacian-norm | Calculus/Laplacian | proven | `03b717e` |
| laplacian-fderiv-apply | Calculus/Laplacian | proven | `9e97531` |
| contdiffon-gradnormsq | Calculus/Laplacian | proven | `9e97531` |
| isharmonicmapon-homext-compl-zero | Calculus/Harmonic | proven | `f3647c0` |
| conformalfield-smul | Calculus/ConformalField | proven | `9285a62` |
| contdiffon-conformalfield | Calculus/ConformalField | proven | `9285a62` |
| fderiv-conformalfield-apply-self | Calculus/ConformalField | proven | `9285a62` |
| gradinner-homext-inner-right | Calculus/ConformalField | proven | `9285a62` |
| gradinner-inner-smul-conformalfield | Calculus/ConformalField | proven | `18fc76b` |
| fderiv-homext-inner-mul-gradnormsq | Calculus/ConformalField | proven | `18fc76b` |
| shiftedjacobiform-add-smul | Link/JacobiBilin | proven | `b125034` |
| inner-conformalfield-eq-zero | Link/Conformal | proven | `f5d4271` |
| energy-le-of-pairing-d4 | Link/LowFour | proven | `047de04` |

- 2026-12-17: run `wf_15101313-cbd` stopped by the orchestrator at the usage limit, after 21 agents; every leaf it finished passed its
  independent verifier (9 of 9, first attempt). The two agents running at that moment had not written to the project files.

- 2026-12-17: run `wf_575d1462-ded` (the four pending leaves): 4 of 4 on the first attempt, all verifiers PASS. The last leaf was
  reported TRANSIT only because the verifier's .olean of Calculus/Laplacian predated its proof; after a rebuild of every project
  module from scratch (6354 jobs, 0 errors, 0 warnings) it is clean.
- Final audit (Stage 3), after the last Lean edit: build 0 errors / 0 warnings; sorry sweep 0 matches; `.blueprint/axiomsAll.lean` (both
  headlines and every node) only [propext, Classical.choice, Quot.sound]; `.blueprint/sigSweep.sh 96b6ffa` no header changed or removed
  and no new public declaration (so no packaging).

- 2026-12-17: independent review `wf_342ab55f-f7d` (3 lean-auditor groups: headline, pairs, calculus): 0 BLOCKING, 3 ADVISORY. main_n5 states
  main.tex's smooth case n = 5, k = 4 faithfully; nonconstancy is used (defect_pos); no hypothesis is added along the chain.
  Not applied (no effect on correctness): (1) no Lean term inhabits IsStableTangentMap 5 4 — x/|x| does by lem:model, which is the
  optional converse direction; (2) the private helper fderiv_fderiv_apply_eq_aux (Calculus/Laplacian) is a special case of
  fderiv_clm_apply_const in the same file; (3) sphere_sq_integral_mul_le holds for any finite measure.

---

# Headline 3: the 24 leaves of the main_n6 blueprint

Started 2026-12-17 from commit `ce957b4` (Phase 1 complete; build green; 24 sorry = 24 `leaf` nodes of "Headline 3" in BLUEPRINT.md;
no out-of-scope sorry). Script `.blueprint/fill6.js` (the n = 4 script with this session's scratch directory and no port sources):
one lean-worker per leaf, leaves of a file in declaration order, at most 5 file chains at once (16 GB machine), an independent
lean-refuter verifier per return, one continuation, revert to sorry after a second rejection, a file audit at the end of each chain.
The ladder file was split first (`ce957b4`) so that its leaves form three short chains.

| file | leaves, in order |
|---|---|
| Link/Residual | contDiffOn_homExt_inner_linkResidual, inner_linkResidual_moments, sum_residualMass, sum_residualExcess, integral_inner_sub_average_sq, perp_mass_ge |
| Link/LinkMoment | integral_inner_conformalField_smul, abs_mean_coupling_le, mixed_coupling_eq, moment_of_raw |
| Sphere/HarmonicPoly | exists_harmonicPoly_of_mem, exists_inner_mul_harmonicPoly, exists_mem_of_harmonicPoly |
| Sphere/SphereMul | coeFn_sphereMul, norm_sphereMul_le, sphereMul_mem_of_zero |
| Sphere/QuadraticMoment | norm_sq_proj_one, weighted_tail_le, cubicComponent_le |
| Link/FiveGram | sum_integral_normSq_conformalField, sphere_sq_integral_mul_mul_le |
| Sphere/EnergyProduct | sphere_energy_inner_mul |
| Link/SingleField | normSq_rotation_le |
| LinearAlgebra/SingularFrames | exists_singular_frames |

Commits of this run:
- `b6d4268` Prove the basic properties of multiplication by a coordinate on L2 of the sphere (HarmonicMap/Sphere/SphereMul.lean)
- `700da10` Prove that spherical harmonics are restrictions of harmonic polynomials and the splitting of x P (HarmonicMap/Sphere/HarmonicPoly.lean)
- `c3bcc16` Prove the sum of the conformal energies and the weighted Cauchy-Schwarz inequality (HarmonicMap/Link/FiveGram.lean)
- `00567bc` Prove the operator-norm bound for the rotation K_b, completing eq:single (HarmonicMap/Link/SingleField.lean)
- `52dcf93` Prove the energy formula for a coordinate times a function on the sphere (HarmonicMap/Sphere/EnergyProduct.lean)
- `44a6b47` Prove the identities for the components of the higher harmonics of a link (HarmonicMap/Link/Residual.lean)
- `db77ce5` Prove the singular value decomposition with ordered entries (HarmonicMap/LinearAlgebra/SingularFrames.lean)
- `fe7dbda` Prove the degree-one projection formula and the Parseval tail bounds on the five-sphere (HarmonicMap/Sphere/QuadraticMoment.lean)
- Link/LinkMoment (integral_inner_conformalField_smul, abs_mean_coupling_le, mixed_coupling_eq, moment_of_raw) and Link/FiveSphere: committed after the final audit.

Run `wf_e66bb828-c97` (57 agents, about 1 h 55 min): 21 PROVEN and 2 TRANSIT (abs_mean_coupling_le, mixed_coupling_eq: complete proofs that
cited a lemma of Link/Residual proved in the same run; clean after the rebuild), every one on the first attempt with an independent
verifier PASS; no continuation, no revert. The fill agent of `moment_of_raw` was stopped by the provider's content filter and returned
nothing (the verifier saw the target unchanged). The orchestrator had already proved it in scratch (a real-number inequality: Cauchy–Schwarz
for the last five components, 48² / 1152 = 2 and 48² · 6 · 7/1920 = 252/5); the hypothesis `0 ≤ y` turned out to be unused and was dropped
(one caller in Link/FiveSphere updated). Independent lean-refuter check afterwards: PASS (statement change only the dropped
hypothesis, caller consistent, axioms clean, main_n6 clean).
Advisories: Sphere/HarmonicPoly carries private copies of the polynomial-Laplacian lemmas of Sphere/Parseval (could be made shared);
Link/Residual has a private basis-general copy of `gradNormSq_homExt_eq_sum_inner`.

Final audit (Stage 3), after the last Lean edit: rebuild of every project module from scratch EXIT 0 (6420 jobs), 0 errors, 0 warnings;
sorry sweep 0 matches; no native_decide / axiom / implemented_by / admit; `.blueprint/axiomsAll.lean` (all three headlines and 331
declarations): only `[propext, Classical.choice, Quot.sound]`, `FiveBox.clear_root` only `[propext]`; statements unchanged except
`moment_of_raw` (hypothesis dropped) and the moved ladder lemmas (`ce957b4`).

---

# Strain inequality (Headline 4, main.tex II.A.2): the 15 leaves

Started 2026-12-23 from commit `de49083` (Phase 1 complete; build green; 34 `sorry`: 15 in scope, 19 baseline = 17 other chapter lemmas of `HarmonicMap/SixSphere/` and
two statements of `HarmonicMap/Statement.lean`, not touched). Script `.blueprint/fillStrain.js`: one agent per leaf group in a scratch folder, at most three at a time;
the orchestrator proves the calculus leaves, installs every proof, compiles in place, and commits per file. Independent verification of the installed files at the end.

| file | leaves | by | commit |
|---|---|---|---|
| Link/Hessian | fderiv_homExt_conformalField, fderiv_homExt_gradNormSq, inner_fderiv_homExt_conformalField | orchestrator | `b089aa7` |
| Link/TensorField | fderiv_homExt_tensorField, fderiv_homExt_smul_gramField | orchestrator | `052b117` |
| SixSphere/Strain | gradInner_comp_comp, integrable_gramNormSq_div | orchestrator | `a9b1d6e` |
| LinearAlgebra/OrthonormalTrace | exists_orthonormalBasis_diagonal | orchestrator | `9034dea` |
| LinearAlgebra/TraceFree | sum_sq_inner_div_normSq_le, sq_sum_symm_traceFree_le | orchestrator | `ee0d013` |
| Link/TensorField | sum_normSq_tensor_deriv | orchestrator | `a54c046` |
| SixSphere/StrainScalar | strain_scalar_le_one, strain_quartic_row₁, strain_quartic_row₂, strain_density_le | orchestrator | `b6dd169` |

All 15 are proved; no statement changed. Workflow `wf_9d2bd9a0-33e` (script `.blueprint/fillStrain.js`) was stopped after its first result: an independent second proof of the
two quartics, not installed. The other proofs were finished here first.

Remarks:
- The quartics have certificates: after the denominators are cleared, the difference is a positive multiple of `(x² - 11/9 x + 1/5)²` (row 1) or `(x² - 287/375 x - 3/100)²`
  (row 2) plus a positive quadratic; `nlinarith` finds the rest.
- `strain_scalar_le_one` does not need `0 ≤ M`, and `strain_density_le` does not need `0 ≤ C`. Both hypotheses are kept (fixed statements, and every use has them), with
  `linter.unusedVariables` switched off for these two lemmas only.

# Part II, remaining chapters (one paragraph per finished chapter)

**II.7, `lastSums_exclusion`** (commit `7829dc0`, `SixSphere/Exclusion.lean`). The statement is unchanged. Departures from main.tex: (a) `T = ∑ x_i p_i²` is bounded with a
quadratic majorant of `y²/(1+y)` on `y ≥ -q` (equality for one entry `1 - q` and six entries `1 + q/6`), which is linear in `d`; the interval `.08 ≤ d < .1176` is cut at `.095`
and `.108`, and on each part a convex quadratic in `d` is checked at the two ends, instead of the concavity of the paper's bound in `d`; (b) for `d < .08` the simpler bound
`T ≤ 7τ²d/.307` is enough; (c) `R ≥ 1 - 6d` is proved pair by pair with Cauchy's inequality for the other five numbers. The hypothesis `x_i < 1.84` is not used (it is kept, with the
linter switched off for this theorem). Two helper agents for this lemma were stopped at the start by an automated safeguard (`[cyber]`, a false alarm on an inequality for seven
real numbers); the orchestrator proved it.

**II.2, `firstTest_trace_nonneg`** (commit `a699fe6`). The statement is unchanged. The column formula is proved for a general function `N ξ + w₀ - (χ₀ + ⟨ξ, a⟩) u` and an arbitrary weight `λ`
in the bound for the mixed derivative, so that II.5.1 and II.6 can use it. Departures from main.tex: (a) the omitted columns belong to a basis chosen perpendicular to the range of the first
harmonic and to the mean, so the linear functions of the paper that measure the difference are zero; (b) the energy of `χ y` is bounded with the degrees 0 and 1 only (eigenvalue 14 from degree
two on), with `‖Π₁(χ y)‖² ≤ (4/21)|a|² ∫ y²` from Cauchy's inequality and the fourth moments; (c) the final inequality is proved pointwise in `ξ` after the spectral bound, with
`(34.4 χ₀ + 16.8) M` for the linear terms (the paper has `34.33 χ₀ + 16.8`) and `χ₀ ≥ .99 + 5.6 M²`.

**Converse, `radial_isometry_satisfies_hypotheses`** (`Model/RadialIsometry.lean`). The statement is unchanged. An admissible field is split as `Ψ = L X + Y` with `X = Lᵗ Ψ` and `Y`
perpendicular to the range of the isometric embedding `L`; the part `X` is the square case (`secondVariation_normalize_nonneg`), and `Y` is covered by the radial Hardy inequality, because
`25/4 - 6 ≥ 0`. Proved by a helper prover, installed after a check of the statement and of the axioms.

**Review of II.2 and II.7** (independent agent): no mathematical finding; statements unchanged, axioms standard. It found wrong line numbers of main.tex in 17 docstrings, which are corrected.

**II.B.1, `degree_coupling`** (commit `bc70a52`). The statement is unchanged. Departures from main.tex: (a) the `1/4` bound for multiplication by `∑ c_i ξ_i²` from degree `j` to `j + 2` is
proved for every sphere of dimension `d ≥ 5` and arbitrary real weights, as `(max c - min c)/4`, with an energy identity (Dirichlet form of `q φ` for a quadratic form `q`), without Jacobi
polynomials; (b) no moments of order six or eight and no tensors: (E.27) follows from the ladder identities for the seven coordinates; (c) `θ ≥ 1 - 5 √(d/6)` is Cauchy's inequality for symmetric
trace-free matrices, with an explicit pair of matrices. `hu` (smoothness) is not used by the proof; it is kept, with the linter switched off for this theorem.

**II.C.2, `lengthVariance_le`** (commit `7610c12`). The statement is unchanged; the theorem moved from `LengthMoments.lean` to `LengthVariance.lean`, which the former imports. The route is new: no
Gamma function, no Laplace transform, no series. `(φ - r)⁴ - …` is bounded on `[0, √(max x)]` by a polynomial in `s = φ² - 1` plus a multiple of a comparison field with mean zero; the bound is a
polynomial certificate in `φ` with coefficients linear in `d`, checked in Bernstein form for four ranges (`r = 1` and `r = 17/20`, small and large `d`), and the radii in between follow by
convexity. The means of `s, s², s³` and of the comparison field come from one integration by parts on `S⁶`.

**II.4, `reducedBounds_of_comparison`** (commit `c6a3e61`). The statement is unchanged; `hk` is not used by the proof (linter switched off for this theorem). Departures from main.tex: (a) the trivial
linear bound `D_f = 12.25 r = 85.75` is used, so (E.AX) and (E.A6) are not needed here; (b) all three rows use `u₀ = 1/10`, `κ = 24 β`, `D_-' = 5 β` and `β = 3/10, 3/10, 2/5`; the first two rows
differ only in the constant `C`, so there are two sets of estimates instead of three; (c) `V_φ = .018 d` in every row; (d) the even series is bounded by a telescoping sum of pairs, which is stated
in general (`tsum_absorb`) and used again in II.5 and II.D. It uses the statements of II.B.5 (the bounds for `a_*`) and II.C.1 (rows 1 to 3). Together with it the Parseval sums of the degree masses
(`degreeMass_sums`, `reducedScalar_relations`), the parity of the projections and the directional steps `Π_m(⟨ξ, a⟩ φ)` were installed; they are used by II.B.3, II.B.4 and II.3.

**II.3, `comparison_sum_nonpos`** (commit `f188fc8`). The statement is unchanged; `hk` is not used by the proof (linter switched off for this theorem). Departures from main.tex: (a) the inequality is proved once, for
tests with a diagonal correction, before the signs of (E.B1) and of the trace are used (`core_comparison`); II.3, II.5 and II.D are three specializations, so the collection of terms in II.5.2 and II.D is not repeated;
(b) the collection is done on real numbers (`core_collect`, `core_final`), with one variable for each quantity of the link; (c) the term `.40 d G` of `Q_j` comes from II.C.2 (`21 · .018 = .378 ≤ .40`), an edge that was missing in
PART2_PLAN.md; (d) the slopes `∫ ξ_i (V_Z · (u - ū))` of the correction are bounded through `7 ∫ ⟨T, y⟩² ≤ ∫ |y|²`. It uses the statements of II.B.2–II.B.5. The identities (E.D), the bound for the projections of degree one
(the last item of II.B.3) and the bound `U'_j ≤ X n_j` were proved on the way and are installed with it.

**II.5, `spreadBounds_of_reducedBounds`** (commit `eff0c23`). The statement is unchanged. Departures from main.tex: (a) in II.5.1 there are no projections onto degrees `≥ 3` and no positive part: one more term, `10 ∫ (odd part
of χ y)²`, in the energy gap makes the omitted column a pointwise quadratic form in the even and the odd part of the height; `λ = 1.1` is the value of II.2; (b) the reciprocal is replaced by its tangent at `u₀ = 0`, so
`ρ₀ = 1 + δ_z z` and `ρ₁ = z / 18`; (c) `κ = 36 β`, `σ = 5`, `V_c = 1.12 d` in both rows, so the projection cost is exactly zero and the rows differ only in `β = .28, .39`; (d) (E.AX) is used with `1 - s - B` in place of
`n_2`. The tables at lines 2149–2153 and 2207–2211 are replaced by two polynomial inequalities in four real variables.

**II.B.5, `angular_inverse_estimates`** (commit `137b4a9`). The statement is unchanged; axioms `propext`, `Classical.choice`, `Quot.sound` only. Departures from main.tex: (a) (E.IA) is not used: the angular defect is an algebraic
expression in the `χ_i`, and the only analytic input is one Cauchy–Schwarz inequality for a pair of axes, `(Γ_i - Γ_j)² ≤ (ν_ij / 18)(x_i - x_j)(χ_j - χ_i)`, proved with `φ² + c` and `c → 0`; (b) integrability of `ξ_i² / φ²`
comes from a uniform bound for the regularized integrals and Fatou's lemma, not from Gaussian integrals; (c) in (E.EM2) the pairing of `φ` with the part of degree two is bounded by
`64 (∫ φ ⟨ξ, T ξ⟩)² ≤ ∫ |V T ξ|²`, from the first-moment integration by parts applied to `√(φ² + δ²) ⟨ξ, T e_i⟩`, instead of the differences `γ_i - γ_7`; the constant is `63/64` in place of `1`; (d) `‖Π_{≥4} φ‖` is not used:
`∫ φ h = -(1/2) ∫ ((φ - 1)² - m) h` for `h` orthogonal to all polynomials of degree at most two. The commit also contains the degree estimates of II.B.3 (all items of `exterior_product_estimates` except (E.PE)).

**II.B.4, `angular_energy_estimates`** (commit `87711a2`). The statement is unchanged; axioms `propext`, `Classical.choice`, `Quot.sound` only. The harmonic-map equation `hharm` and the frame `hF` are not used by the proof
(linter switched off for this theorem). Departures from main.tex: (a) in (E.AP) the length `φ = |V|` is replaced by `√(φ² + δ²)`, whose squared gradient is at most that of `φ` (closed formula, also at the zeros of `φ`), and
`δ → 0` is only the continuity of integrals with a parameter; (b) in (E.D1) the pairing `∫ (V · p) ⟨ξ, b⟩` is written as a sum over the target coordinates before the ladder norms `7/33` and `32/143` are used; the degrees `≥ 5` are
treated with the bound `|⟨ξ, b⟩| ≤ 1`, as in the paper.

**II.B.3, `exterior_product_estimates`** (commit `ba905c6`). The statement is unchanged; axioms `propext`, `Classical.choice`, `Quot.sound` only. Departures from main.tex: (a) the convergence of the series in (E.PE) is not
proved: every partial sum is bounded (each term is a sum of three squares plus a telescoping difference), and a divergent `tsum` is `0` in Lean, for which the claim is trivial; for a smooth link the series does converge, so nothing
is lost; (b) the codifferential of `u_j ∧ dV` is not used: the current is paired with the gradient of an explicit test function, and the pairings are computed with the product rule and Green's formula; (c) (E.A4) is not used: the
lower and the upper projections are computed with directional steps `Π_{j±1}(⟨ξ, a⟩ φ)` and the ladder identities; (d) (E.CT) is proved for singular values that may be zero, by an algebraic trace inequality, without a limit;
(e) in (E.PD) the gap is applied to the components of `u ∧ v`, whose means vanish. In the same commit two auxiliary definitions (`rowDefect`, `secondBracket`) moved to `HarmonicMap/Defs/`.

**II.6, `sevenTest_trace_nonneg`** (commit `2c469aa`). The statement is unchanged; axioms `propext`, `Classical.choice`, `Quot.sound` only. This chapter departs most from main.tex, and the proof is much shorter: (a) `λ = 4/3`
instead of `1.24`; (b) the omitted height has one splitting `y = β + ⟨ξ, T ξ⟩ + h` (mean, part of degree two, rest), so the projections of degree three and of degree `≥ 4`, the parity, `∫ y_L⁴ ≤ 8 L_y⁴`, (E.22), (E.23) and the
quartic inequality are not needed; (c) the mean is estimated by `36 β² ≤ Z₀ (3.276 G + 9.896 H)²`, `G² = ∫ ⟨ξ, T ξ⟩²`, `H² = ∫ h²`, from two integrations by parts for the residual `u - ū - A ξ`, without the pairing with `Λ` in all
degrees; (d) `χ₀ ≥ 1 + .23 Z₀` is used where the paper uses `χ₀ ≥ 1` (it pays for the cruder estimate of the mean); (e) the retained square enters through `u · N ξ = (.36 + |N ξ|² - |.6 u - N ξ|²) / 1.2` and the fourth moments of the
sphere; (f) the final inequality is a quadratic form in `(|β|, G, H)`, proved by two explicit sums of squares, at `Z₀ = 0` and `Z₀ = .16`. All constants were checked in exact arithmetic before the proof was written.

**II.C.1, `inverseMomentConstant_table`** (commit `b994844`). The statement is unchanged; axioms `propext`, `Classical.choice`, `Quot.sound` only. Departures from main.tex: (a) no gamma functions and no Gaussian integrals: the Laplace
formula `∫ (1 + t φ²)^(-7/2) = ∏ (1 + x_k t)^(-1/2)` is proved by an integration by parts on the sphere and a differential equation in `t`; (b) the constant `R(k)` is replaced by numbers `(7168/1225) / ((m - 2) B²)` at five
exponents `m`, where `B` is an elementary integral over `(0, ∞)`; so the monotonicity and the convexity of `R` are not needed; (c) the reverse Hölder inequality is proved by comparing `Z^(-2/m)`, which is convex, with a linear
function (single crossing); (d) in two rows of the table the auxiliary numbers `η`, `c_inv` differ slightly from the paper (rows 3 and 4: `.0699, .0714` and `.0699, .0665`), because `R(35/6) ≤ 1.0699` is used; the constants `C` of
the table are those of the paper.

**II.B.2, `third_harmonic_inequality`** (commit `9189ba2`). The statement is unchanged; axioms `propext`, `Classical.choice`, `Quot.sound` only. Departures from main.tex: (a) (E.S) is not solved for `m` and `k_e`; two termwise linear
combinations of the three spectral identities, over all degrees `j ≥ 0`, replace (E.S) and (E.S1), so `P_3` and `Ψ` do not appear; (b) (E.TR) is proved by testing `Π_2(ξ_i u_3)` with explicit quadratic harmonics, which needs only
fourth moments of the sphere, not the tensor of third-order coefficients; (c) the inversion of the rank-one form and the following Cauchy step are replaced by the explicit parameter `l = A_*`, so singular values equal to zero need no
limit; (d) the planar vectors `b_j` of the odd tail are replaced by a recursion for a tridiagonal nonnegative form; (e) the target follows from `third_harmonic_core`, the inequality before the third harmonic is estimated.

**II.D, `lastSums_nonpos`** (commit `f9e0952`). The statement is unchanged; axioms `propext`, `Classical.choice`, `Quot.sound` only. Departures from main.tex: (a) the two rows are the core inequality of II.3 with explicit rational constants;
(b) (E.JW) is proved with one explicit symmetric function `f_ij = (.985 τ / (x_i x_j) + .132 / (x_i + x_j)) / 1.432` instead of the maximum on each pair, so `L_ij`, `D_ij`, `U`, `A'` do not appear; (c) at degree four the bound
`D'_j ≤ (17/8) X n_j` is enough, so (E.ZD) and `θ_4` are not needed; (d) the square root in (E.AX) is replaced by `(√B + √(4 n_2 / 3))² ≤ 4 B + (16/9) n_2`.

**Review of all of Part II** (2026-12-25, corrections in commit `859f37d`; 20 independent agents). Seven reviewers, one for each of: the frozen statements, the assembly, axioms and cleanliness, II.A and II.1–II.4, II.B.2 and II.C.1, II.5, II.7 and II.D, library quality; two more agents checked
the serious findings. No mathematical finding, no P0 or P1. The reviewer of II.B.2 and II.C.1 had not opened 13 of the 27 files; three more reviewers read these files completely, again without a mathematical finding. Corrected after the reviews: duplicate lemmas
(two derivative lemmas of `Link/Hessian.lean` now hold for any target space; the facts on the spread are in `SixSphere/SpreadBasic.lean`; the isometry invariance of the sphere measure is only in `Sphere/Isometry.lean`), hypotheses that are not needed
(`coupling_scalar`, `qbound`), and ten lemmas that nothing used or that repeated another one. Eight agents compared the 488 docstrings of Part II that cite `main.tex` with the paper; 99 wrong references and one wrong constant in a docstring are corrected, in addition to the 14 references found by the reviewers.
Seventeen unused lemmas are kept on purpose (rules for bivectors and tensor steps, tables of constants of the tests, `strain_inequality_six`). The repository now has the files `LICENSE` (Apache-2.0) and `NOTICE` (the copied code and its authors; `main.tex` is not covered by the license).

# Part III (`pr:self`, `d = k = 6`)

**III.1 to III.7D.4** (commits `08fc3e7`, `fba1925`; proved in an earlier campaign with another assistant, from 2026-12-26 to 2026-12-30). The chapter notes, the list of declarations and the changes to main.tex are in `PART3_PROGRESS.md`. The
work was not committed until 2026-12-30; before the commit the whole library was rebuilt from disk (14,748 jobs, only the three open statements used `sorry`). The end of this part is `isometry_or_og_self`: a nonconstant stable smooth link is an
isometry or satisfies one signed inequality on the singular frame, (FS1) before its scalar form.

**III.7D.4 and III.8** (`SixSphere/SelfFinal*.lean`, `SixSphere/SelfClassification.lean`, `Defs/SelfFinal*.lean`). The necessary inequality (8.11) and the contradiction with it. Numerics first: the exact checks at the end of main.tex passed, and the
Lean expression in `isometry_or_og_self` was compared with the right side of (8.11) on 3.6 million random and extreme parameter values (least difference 1.47e-5, at `p = L = g = 0`, `R = .33`). Departures from main.tex: (a) (FS1) is not
written down as a separate statement; its terms are collected directly in the four nonnegative products `X²`, `V²`, `(XV ∓ Y)/2`; (b) the inverse costs are written with dual variables, `b²/(4d) = max (b e - d e²)`, and in the same way for the
matrix `M`; at fixed dual variables the form is affine in `Y`, `R` and in the monomials `pʳ gˢ`, and concave in `L`, so (8.5), (8.6) and the Bernstein step need no convexity of quotients; (c) the chords of the function in (FE2) are replaced by
lines with decimal coefficients, and the check compares them with all nine affine pieces at every index; (d) in the last line of (8.9) the bound for `B` is one polynomial inequality of degree `(10, 3)` with positive Bernstein coefficients; (e) the test
(8.17) is used in a weaker form: `B_* > 0` in place of `B_* > .38`, a non-strict discriminant, and `T, t_-, g ≥ 0` in place of `T ≥ t_- ≥ g ≥ 0`. The check runs in the kernel on all 1,800 indices and both signs (`decide +kernel` on `ℚ`, ten files, about 2.5 minutes with two threads); the polynomials are lists of rationals with proved evaluation
rules, so no table of results is trusted. One intermediate definition changed: `selfOFTrace` keeps the bound on the fifth trace coordinate with the sign of `Y`, which (8.8) needs. `link_classification_d6_self`, `main_n7_self` and `main_n7` depend only
on `propext`, `Classical.choice`, `Quot.sound`; their statements are unchanged.

**Review of all of Part III** (2026-12-30, corrections in commit `b6d984e`; 26 independent agents). One reviewer for the headline statements and their definitions, one for III.7D.4 and III.8, and 24 for the other 3,798 files, ordered by the part of
main.tex that they formalize. The section reviewers read all docstrings, definitions and statements in full and shortened proof bodies (the kernel checks the proofs); the tool logs show that every page was opened by its reviewer. No mathematical finding, no P0
or P1. Corrected after the reviews: 200 declarations that nothing used and 66 files that became empty are removed; 68 copies of lemmas are merged into 55 shared ones (nine of them had repeated private lemmas of Part II, which are now public);
55 references to main.tex, and the docstrings that were wrong or described removed lemmas. All 1,890 line references of Part III were tested against the section and equation tags that they name, and read by the reviewers. Kept on purpose: ranges that
are a few lines too generous; special cases of more general lemmas that are not exact copies; the long lists of conclusions in the chain `isometry_or_*_self`, which could become one definition.

**The combined theorem: `th_main_smooth`** (`HarmonicMap/MainTheorem.lean`; approved and frozen by the author on 2026-12-30, commit `12d0489`). One equivalence for all cases `4 ≤ n = k + 1 ≤ 7` and `n = 7 ≤ k`: `U` is a nonconstant smooth stable homogeneous harmonic map if and only if
`U x = O (x / |x|)` for `x ≠ 0` with `Oᵀ O = 1`. It uses only the statements of `Statement.lean` and one new lemma, `IsStableTangentMap.congr`: the hypotheses do not depend on the value at the origin.

**Final check after the review** (2026-12-30). The first build after commit `b6d984e` failed in six modules: five merged lemmas were still used under their old names in 16 files, and two hint lemmas had been removed although a tactic used them.
Repaired in `18d12f9`; a docstring line that was too long is shortened in `c20c2d3`. The full build then passed: 14,678 jobs, no error, no warning. `.blueprint/axiomsAll.lean` prints `propext`, `Classical.choice`, `Quot.sound` for all headline theorems and
for `th_main_smooth`. `git diff 877c543 -- 'HarmonicMap/Defs/SixSphere*.lean'` is empty, and `python .blueprint/sig_sweep.py 877c543` reports nothing in `Statement.lean` or `Defs/`. Outside the frozen names it lists 14 lemmas and definitions of Part II
that are removed or merged into private copies, and one that is now public.

## RESUME POINTER

Parts I, II and III are proved, reviewed and merged into `main` locally (not pushed). Nothing is open in the proofs. The author froze `link_classification_d6_self`,
`main_n7_self`, `main_n7` and `th_main_smooth` (`HarmonicMap/MainTheorem.lean`) on 2026-12-30 at commit `12d0489`; see `CLAUDE.md` and `STATEMENT_PLAN.md`. A change in a file deep in the import tree rebuilds Part III for several hours (`LEAN_NUM_THREADS=2 lake build HarmonicMap`); a change of a docstring recompiles only its own file.
