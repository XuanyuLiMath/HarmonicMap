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

## Commits

- `4e842d9` State the smooth classification for n = 4 and its link-level reduction.

## RESUME POINTER

Stage A done. Stage B in flight: Workflow run `wf_9604ffb4-c1f` (task `wq1sesvdz`; script
`~/.claude/projects/D--27621-lean-HarmonicMap/6d0d2482-…/workflows/scripts/blueprint-stage-b-wf_9604ffb4-c1f.js`) decomposing `link-of-homogeneous` and
`link-classification-d3` (3 independent `lean-worker` decomposers + 1 reconciler per node). On resume:
if the Workflow result is not recorded below, re-run Stage B; otherwise persist the reconciled children
into BLUEPRINT.md and start Stage C.
