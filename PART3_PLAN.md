# Part III · Codex plan for the six-sphere self-map case

**Status, 2026-12-30: proved.** `link_classification_d6_self`, `main_n7_self` and `main_n7` have complete proofs with the axioms `propext`, `Classical.choice`, `Quot.sound` only, and the full build has no error, warning or `sorry`. The approval steps, the pilot and the team rules below belong to the earlier campaign and are kept as a record; the statements in `HarmonicMap/Statement.lean` were not changed. The review, the cleanup, the line references, the proposal `th_main_smooth` and the final build are also done; see the resume pointer of [FILL.md](FILL.md) for what is open with the author. The [pilot packet](PART3_PILOT.md) and the [progress log](PART3_PROGRESS.md) record the earlier work.

## Brief for a new Codex session

> Use `$lean-orchestrator` and `$lean-workflow` in this checkout. Read `CLAUDE.md`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `STATEMENT_PLAN.md`, `PART2_PLAN.md`, the resume sections in `BLUEPRINT_PROGRESS.md` and `FILL.md`, `REUSE.md`, this plan and `PART3_PROGRESS.md`. Inspect the worktree and current sources before using historical status claims.
>
> Formalize the smooth `n = 7, k = 6` case in `main.tex`. Prove `pr:self` for a nonconstant link, derive `main_n7_self` using `pr:link`, and combine it with `main_n7_high` to obtain `main_n7` for every `k ≥ 6`. Use the existing signatures in `HarmonicMap/Statement.lean`. Leave the Sobolev, stationarity and external regularity arguments outside this project. Keep the closed stability threshold, the normalized sphere measure and the positive-dilation convention.
>
> The pilot below was rehearsed. Continue using native Codex subagents for independent source review, reuse searches, bounded proofs and fresh proof review. The updated goal restores approval of the exact commands before freezing. The pilot and plan were approved in principle. The direct projection in §B and the three proposed isolated headline drafts are still awaiting specific approval. Only the coordinator owns shared definitions, frozen files, graph, evidence, builds and integration. Preserve other sessions' edits. Never turn an unproved step into a hypothesis.

## Pilot · III.1.2, equations (10)–(11)

**One target.** [`HarmonicMap.isometry_or_energy_bounds_self`](HarmonicMap/SixSphere/SelfEnergy.lean#L44) is the existing candidate. Its exact type and independent pre-review are in the [handoff](PART3_PROGRESS.md#pilot-statement). This pilot tests the workflow on an actual result with an existing consumer in III.1.3. It requires no new mathematical assumption or headline.

**Before either seal, check compatibility.** The installed `check_frozen_anchors.py` scans all project placeholders and requires every listed project definition in the closure to have a manifest owner. The existing three drafts share `Statement.lean`, the umbrella imports them and the frozen definitions are grouped in files. A pilot-only manifest cannot pass those global checks. First run the pilot as a local rehearsal, with no formal credit. Then present a separate migration decision covering the three exact headline commands, quarantine, imports, and a checker-compatible treatment of the existing frozen definitions. Preserve the files and existing freeze at `877c543` pending explicit approval. Check the proposed migration on an isolated copy, compare exports and definitions, and rerun the global checks before claiming either seal.

1. **Reconstruct.** Read [`pr:self`](main.tex#L4181), [III.1.1](main.tex#L4377) and [III.1.2](main.tex#L4483). With `B = ‖ū‖²`, `E = ∫ |∇u|²` and `a = (355/32 − 7E/12)/14`, (10) gives `EB ≤ a(E − 6 + 6B)`. At `E ≤ 6` equality forces orthogonality. Otherwise establish every bound in (11), including the degree-two estimate and the strict constant `.2`. Record that the existing route uses only the necessary projections of (9).
2. **Statement review.** Use `lean-project-architecture`, `lean-naming-style` and `lean-statement-audit`. The coordinator prepares a transient one-declaration module and its provider, elaborates the full command, and commissions a read-only audit against the source. Show the author the exact module, imports, binders, conclusion, any definition bodies, proposed proof layout, split policy, deviations and audit findings. Wait for authorization of these exact bytes. Approval of this plan alone leaves the statement open.
3. **Statement seal and caller checks.** For review, keep the public theorem in `SixSphere/SelfEnergy.lean` and put its existing implementation and helper in `SixSphere/SelfEnergyProof.lean` under a separate provider name. Check that the existing consumer still elaborates. Avoid new placeholders for this already compiled result. After the compatibility review and explicit approval, register one owner and one manifest record with source revision/range, version, approval, export, path, declaration and definition hashes, provider and state. Preserve the current worktree until that migration is reviewed.
4. **Graph review.** Only after the statement seal, use `build-proof-dependency-graph` to extract the pilot's source dependencies. A different reader checks every edge, omitted prerequisite and external input against the TeX. Each edge points from a claim to a prerequisite. The coordinator maps each source obligation to an export and its exact use site in a separate evidence ledger. Identify unused conjuncts and alternative routes. Check each conditional premise has a producer and that no producer depends on the claim it serves. A compiled file alone cannot close a source obligation.
5. **Proof seal.** Reuse `energy_mean_le_self`, `energy_quadratic_le_self`, `energy_splitting`, `defect_pos`, `eq_affine_of_energy_le` and `orthogonal_of_affine`. Verify both branches. III.1.3 consumes the energy and mean bounds and obtains the conformal-mass estimate separately. A fresh reviewer checks the argument, premises, definition bodies, constant dependence and actual use. Compare the elaborated declaration and its definition closure to the approved base. Check that the frozen body only applies the registered provider to the explicit arguments in order. Require the build, isolated axiom scan and kernel replay described below. A failed check reopens the task. Record remaining obligations before scaling up.

**Next decision.** The approval request covers [§B](PART3_PILOT.md#b-direct-projection-on-l²), [the three drafts](PART3_PILOT.md#three-headline-drafts) and the [export change](PART3_PILOT.md#statementlean-diff). For B, the original files and uses stay intact and the new statement requires a separate proof on the smooth L² input. For the quarantined drafts, obtain the headline placement exception and resolve the definition ownership issues before registration. Once the pilot passes, run the same checks for the existing (20)–(21) candidate. Preserve `Statement.lean` as the public entry point. Never silently relocate the existing draft declarations or change previously approved signatures.

## Codex team and ownership

Use up to three workers with disjoint files and independent reviewers. Serialize expensive Lean runs on this machine. Select the following models explicitly for new workers with self-contained briefs and fresh context. Recheck available models on resume. Sonnet was unavailable in Codex on 2026-12-26. Specify `gpt-6.3-astra` for new nontrivial proofs and independent audits, using fresh context for each assignment.

| Role | Codex model and effort | Scope |
|---|---|---|
| Search or routine algebra | `gpt-6.2-sol`, medium | Search the pinned library and project, report exact types and missing hypotheses, or prove one approved scalar lemma |
| Mathematical proof | `gpt-6.3-astra`, high | One approved identity or estimate in one owned module |
| Independent reviewer | `gpt-6.3-astra`, xhigh | Read-only source, topology or proof audit, never of its own work |

The coordinator retains the shared branch and cache. Workers never run Git operations, parallel Lake builds, cleanup, pin changes or external publication. For search use `lean-search-discovery`, for proof use `lean-proof-patterns`, and for measured elaboration issues use `lean-elaboration`. Search local Mathlib and project APIs first. Follow `CLAUDE.md` for wider searches and provenance in `REUSE.md` before building new infrastructure.

Every dispatch must fill this brief. Return a missing input to the coordinator with its precise Lean type and source location.

```text
Role, model, effort, skills, time budget
Pinned base, exact source lines and labels, relevant rulings
One goal, approved Lean export, explicit prerequisites and permitted imports
Owned path and names, read-only paths, concurrent owners
Validation command, expected output, who schedules it
Stop on source conflict, insufficient API, ownership conflict or budget
Handoff with files, exact results, commands, outstanding risks and next consumer
Reviewer only — try to refute, list every expanded binder, finish with VERDICT: PASS or FAIL(reason)
```

## Work sequence after the pilot

This is a planning outline. Build and review the formal dependency graph only after the corresponding declarations are approved.

| Source in `main.tex` | Required handoff | Parallel work and dependencies |
|---|---|---|
| [III.1.1–1.3](main.tex#L4377), 4377–4824 | (10)–(11), (14)–(15), (20)–(21) in one fixed singular frame | Check the existing energy and comparison proofs. Track full series statements separately. |
| [III.1.4](main.tex#L4825), 4825–5100 | (PL), (S), (S1), (Q)–(Q4), cubic bounds | Separate spectral identities from projection estimates. Confirm both lines of each joint identity. |
| [III.1.5–1.7](main.tex#L5101), 5101–6119 | Diagonal variations, angular inverse, selectable (GC) | Work on (DI) and inverse estimates independently after fixing shared notation. Check the spread range first. |
| [III.1.8–1.23](main.tex#L6120), 6120–9753 | (G1)–(G9), then (G10)–(G14) | Preserve strict bounds, the pre-(J9) estimate and the same ordered axes. Verify arithmetic intervals separately from the geometric implications. |
| [III.1.24–1.27](main.tex#L9754), 9754–10416 | (G16)–(G19), (MB3)–(MB4) and displacement bounds | Keep all moments in the chosen frame. Extract the elementary (FR4) consequence and parameter choices (FI18) early to avoid later cycles. |
| [III.2A–2D](main.tex#L10417), 10417–11780 | (W7), corrected smooth test and (2B.3) | After 2A.1, split angular formulas in 2C from radial estimates in 2D. Check admissibility at the poles. |
| [III.3A–3E](main.tex#L11781), 11781–13609 | Spherical comparison (RE11), (RE12), (FI26), moment bound | Split odd and even estimates after 3A. Retain the positive term used at line 13259 and the estimate before costs at 13270–13273. Use the uniform (M.12) bound and four scalar quadratics in (M.13). |
| [III.4A–5H](main.tex#L13610), 13610–18563 | Weak and strong estimates through 4G.4 and 5H | Give the signed trace contribution in (AK2) one owner across 4A.5, 4G.4 and 5A.3. For (WR6) compute the two projections directly and use the shifted quartic and sextic forms. For (WH6) use the radius moments through degree 16 for both parities. For (WH10) clear the denominators and check the four forms and three polynomials in the Bernstein basis. For (AK1) expand the potential and complete squares at radius 3/4. Integrate both mixed residuals in (AK2) by the radius recurrence and include the zero case. For (HT) test the trace against degrees at least four and use the bound 1.25 for the squared norm. For (HT5) apply the signed Frobenius formula separately in the two directions and compare degree-12 Bernstein coefficients. For (FE2) rescale b and the sixth coefficient before checking the three trailing principal minors at each knot. For (SC3) keep the two squares in Y and integrate the affine test error with moments −2 through 10. Use (WH17) for the two even costs and one degree-13 test for both parities in 5D and 5G. For (OC3), check the original affine weights with one degree-20 Bernstein table on the whole radius interval. For (OH1) center the two numerators at 487 and −1155 and bound the determinant at g = 0, 3 on each half interval with degree 24. For (ON) and (5F.4) use degree 12 in the radius and integrate the exact potential and its shifted square. |
| [III.6A–7D](main.tex#L18564), 18564–21479 | (FL3), (FR26), (FS1) | Test the centered energy on W − λe₃ for (ET2). Use the seven degree-24 checks of 6C and 28 quadratic tests for (FI29). Use radius moments through degree 30 and Pythagoras for (7B.1), (EV13), (7B.4) and (7B.5). Apply the .708 skew bound to every pair for (FI17). For (FI23), use (X − 35V)² ≥ 0 on the full parameter interval. Audit inverse forms and all parameter endpoints. |
| [III.8](main.tex#L21480), 21480–21925 | Contradiction to (8.11), including `g = 0` | Prove Bernstein coverage for (8.15)–(8.17) and all 30 × 4 × 5 × 3 = 1,800 indices for both signs in Lean. Python can generate test data only. |
| [Classification](main.tex#L21929), 21929–21940 | `link_classification_d6_self`, then `main_n7_self`, then `main_n7` | Use `link_of_homogeneous 6 6`, normalize nonzero witnesses, split `k = 6` or `7 ≤ k`, and reuse `main_n7_high`. Check the converse at `k = 6` via `radial_projection_satisfies_hypotheses`. |

### Initial bounded searches

- **Spectral lane.** Inspect `weighted_spectral_identities`, `weighted_spectral_Ra`, `weighted_spectral_Rb`, `weightedMass_one`, `weightedPair_one`, `odd_tail_ge` and `third_harmonic_core`. The raw sums include degree one. `SixHarmonics.M` and `.N` erase it and divide by `t`. Account explicitly for the cubic pair. Proposed ownership is `HarmonicMap/SixSphere/SelfSpectral.lean` after review.
- **Projection lane.** Compare `ladder_coupling` and `degree_coupling` with (PL), (Q) and (Q4), including zero mass. The simplified Part II bound on `N 2 ^ 2` loses terms needed for (Q4). Inspect `degree_four_scalar` and `sum_normSq_degree_four_le` before proposing an extension. Proposed ownership is `HarmonicMap/SixSphere/SelfProjection.lean` after review.

**Range check before III.1.6.** (21) gives `spread x < 1.51`. [`angular_inverse_estimates`](HarmonicMap/SixSphere/AngularInverse.lean#L99) requires `spread x ≤ 1.35`. Check whether the additional bound on `Z₀` applies in each branch or prove the required extension. Using the later (G1) to justify its own inputs would be circular. Similarly, inspect `arrayForms_six` and `reducedTrace_nonneg` for (DI) since the Part II trace theorems requiring `7 ≤ k` cannot be instantiated here.

## Integration and evidence

- Preserve Lean and Mathlib v4.36.0. Use the shared Windows checkout. The [Part II memory note](PART2_PLAN.md#L354) records failures on 16 GB. Start with one coordinator-run Lake job and `$env:LEAN_NUM_THREADS = '2'` in that process. Schedule worker checks separately. Increase concurrency only if measurements support it.
- Run `lake build HarmonicMap.SixSphere.SelfEnergy`, then `lake build HarmonicMap.SixSphere.SelfInitialBounds` for the pilot consumer. Rebuild `HarmonicMap.Statement` after changes to shared inputs. Run `sh .blueprint/sigSweep.sh 877c543` and `git diff 877c543 -- 'HarmonicMap/Defs/SixSphere*.lean'`. Check all frozen names and definition bodies and scan new files separately. No dependency rebuilding, cache deletion, heartbeat overrides, custom axioms, `native_decide` or hidden placeholders.
- Use a transient `lake env lean --stdin` probe for local `#print axioms`. Accept only `propext`, `Classical.choice` and `Quot.sound`. For a seal, use a trusted base for statement comparison, independent dependency and axiom checks, and an isolated clean project build and kernel replay. Preserve pinned dependency artifacts. Verify the checker setup on Windows first, including negative tests. The bundled Unix worker scripts use `fcntl`. If unavailable, keep local results marked as local and record the missing evidence.
- Only an expressly approved, manifest-bound one-declaration draft may use `by sorry`. Quarantine it and its provider. No proof worker imports the umbrella `HarmonicMap` or `HarmonicMap.Statement`. A mismatch needs a versioned correction and fresh approval. Never weaken a theorem or silently change a convention.
- After each integration update [`PART3_PROGRESS.md`](PART3_PROGRESS.md) with base, exact names, source lines, files, consumer, reviewer, checks, axiom sets, deviations, pending work and the four counts. Keep graph topology, manifest, evidence and errata distinct. No commit or push is part of this planning step.
