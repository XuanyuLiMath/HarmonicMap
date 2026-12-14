export const meta = {
  name: 'fill-genuine-leaves',
  description: 'Prove the genuine-math leaves of the main_n4 blueprint: one lean-worker per leaf (serial within a file), independent read-only verification, one continuation on failure, revert to sorry after a second failure, file-level audit at the end of each chain',
  phases: [
    { title: 'Fill', detail: 'lean-worker per leaf, files in parallel (capped), leaves of a file in order' },
    { title: 'Verify', detail: 'lean-refuter per return: frozen signature, forbidden tokens, compile, axioms' },
    { title: 'File audit', detail: 'lean-refuter per finished file: whole-file compile and axioms' },
  ],
}

// args: { concurrency: number, groups: [{ file, leaves: [{ id, decl }] }], attemptNote?: { [id]: string } }

const ROOT = 'D:\\27621\\lean\\HarmonicMap'
const SCRATCH = 'C:\\Users\\27621\\AppData\\Local\\Temp\\claude\\s\\815524904363\\scratchpad\\fill'
const LEAN_CMD = 'lake env lean -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false -DmaxSynthPendingDepth=3 <scratch file>'

const ANTI_DEFER = `NO-ASSUMPTION PRINCIPLE (BLOCKING — every line of proof you write):
  You ASSUME NOTHING EXISTS. Every Mathlib lemma you \`exact\`, \`apply\`,
  \`rw [\`, \`simp [\`, or cite must be verified IN THIS DISPATCH by
  WebFetch on https://leanprover-community.github.io/mathlib4_docs/<Path>.html
  or grep on a local Mathlib checkout. Do NOT cite from training-data
  memory — Mathlib reorganises; names you "remember" are wrong more
  often than right. Every project identifier you cite (the leaf's own
  signature read at its \`decl\`, white-list entries, proven
  siblings/children, base infra) must be verified IN THIS DISPATCH by
  Read/grep — open the file and confirm the signature before relying on
  it. The white-list NAMES what you MAY use; it does not certify you've
  identified it correctly.
  If you cannot verify a needed lemma in budget: DO NOT cite it. Return
  BLOCKED with the precise Lean signature you wished existed as a
  prerequisite. A truthful "could not verify X; here is the
  prerequisite" beats a proof that compiles by accident.
  Red flags — verify, do not write the step: "this follows from
  \`Real.continuous_log\` (probably)"; "Mathlib has a Hölder lemma here,
  maybe \`inner_mul_le_norm_mul_norm\`"; "the chain rule is
  \`HasDerivAt.comp\` I think". Each is a guess; verify first.

EXISTENCE SEARCH IS MANDATORY BEFORE ANY "MISSING" CLAIM (dual of
NO-ASSUMPTION): "I could not find it" ≠ "it does not exist". A false
"missing" is the costliest signal — it spawns duplicate infra. Before
returning BLOCKED on a missing lemma, run BOTH: goal-directed
(\`exact?\`/\`apply?\`/\`rw?\`/\`simp?\` at the proof point via \`lake env
lean\`; narrow the goal with intro/refine if \`exact?\` times out) AND
library (\`#leansearch "…"\`, \`#loogle <pattern>\` — LeanSearchClient is a
project dep) PLUS grep \`HarmonicMap/\` by ≥3 name variants +
the conclusion type-shape. Your BLOCKED MUST list every query. No query
log → BLOCKED rejected as unverified.

ABSOLUTE PROHIBITION ON HYPOTHESIS-PACKAGING (worst violation —
orchestrator REVERTS your diff and re-dispatches LIED):
  You may NOT add a hypothesis to the theorem signature whose type
  matches (or trivially destructures to) the conclusion and return it.
  You generally add NO hypotheses — the leaf's signature is FROZEN by
  the blueprint and the glue above compiled against it. Changing your
  own signature at all (even a "genuine-looking" hypothesis) is
  FORBIDDEN: if the leaf truly needs a hypothesis it lacks, that is a
  blueprint defect → return BLOCKED, do not self-modify.
  Patterns that trigger REVERT: \`(h:<concl>) := h\`; \`:= by exact h\`;
  \`:= by refine h\`; existence-shape hyp matching conclusion then
  \`obtain ⟨…⟩ := h; exact ⟨…⟩\`; splitting the conclusion across
  hypotheses; \`noncomputable def f (h:T):T := h\`.
  Allowed: USING genuine hypotheses already in the signature; composing
  PROVEN results + cited infra/Mathlib; private helper defs/lemmas
  inside the body.

YOU MAY dispatch the READ-ONLY research specialist \`subagent_type:
lean-researcher\` — to run an existence search, enumerate candidate
lemmas, or probe a counterexample (it returns evidence + a query log) —
rather than guessing or burning your own budget on the hunt. You may NOT
dispatch any agent that WRITES files: every edit to your leaf's file is
yours alone and you report one diff. A write sub-dispatch breaks the
orchestrator's per-file serialisation and audit chain.

IF THE LEAF IS FALSE / MIS-STATED AS GIVEN: do NOT package or
work-around. Return a STRUCTURED RESTATEMENT: name the precise defect
(false-as-stated counterexample; missing hypothesis; wrong target) AND,
if a sibling node already carries the hypothesis you need, NAME that
sibling (file:identifier) and the exact hypothesis to mirror. This lets
the orchestrator fix the signature in one step instead of guessing.

You are FORBIDDEN from "completing" by leaving \`sorry\` in the target;
replacing it with \`admit\`/\`axiom\`/a new \`class\`; introducing a new \`def
: Prop\` as a hypothesis; or hypothesis-packaging.

NO PARTIAL — IF YOU CAN DO IT, DO IT ALL. Session length / context
pressure is NOT an obstruction; your context is large and your capability
is high. You do NOT get to "ship part of the proof and ask for another
agent to continue". FINISH the leaf. There are exactly these honest
returns and no "partial" among them:
  - PROVEN — the leaf is fully proved; \`#print axioms\` is clean.
  - TRANSIT — your OWN body is complete and non-packaging, but it cites
    a still-\`sorry\` sibling/baseline leaf so \`#print axioms\` transits
    that \`sorryAx\`. This is finished work, not partial — report which
    sibling it transits. (Do NOT introduce your own new sorries to
    manufacture a TRANSIT; only an honest citation of an existing
    sibling leaf counts.)
  - BLOCKED — a genuine prerequisite is missing; you ran the mandatory
    existence search (logged) and it is absent. Touch no files beyond
    leaving the original target \`sorry\`; give the precise missing Lean
    signature + query log.
  - RESTATEMENT — the leaf statement is false / vacuous / mis-stated;
    return the structured restatement above (defect + sibling carrying
    the needed hypothesis).
NEVER claim PROVEN when audit would fail — lying is the worst violation.
"I made partial progress, please continue" is NOT a legal return.

GENUINELY mathematical hypotheses already in the signature are the
theorem statement, not defers — use them. "γ is a geodesic", "v ≠ 0",
"g positive definite" are fine to USE; you may not ADD any.

STYLE: no copyright header (esp. Synthetic/); English on disk (Chinese
only in user chat); appropriate namespace; \`noncomputable\` where
needed; build clean (zero errors, zero warnings; narrow \`set_option
linter.X false in\` only when genuinely irrelevant); no commits
(orchestrator commits).

OUTPUT (≤220 words; code is on disk, do not echo it):
  - lines shipped / cap
  - status: PROVEN | TRANSIT | BLOCKED | RESTATEMENT  (NO "PARTIAL")
  - TRANSIT: which sibling/baseline leaf your body transits (file:identifier)
  - BLOCKED: precise missing lemma (Lean signature) + existence-search query log
  - RESTATEMENT: the defect + (if applicable) sibling file:identifier carrying the needed hypothesis
  - \`#print axioms <target>\` verbatim (sorryAx-via-sibling/baseline is fine for TRANSIT)
  - one-line "what's next" for the orchestrator

Project rules: CLAUDE.md.`

const FILL_RESULT = {
  type: 'object',
  properties: {
    leaf: { type: 'string' },
    status: { type: 'string', enum: ['PROVEN', 'TRANSIT', 'BLOCKED', 'RESTATEMENT'] },
    lines_shipped: { type: 'number' },
    print_axioms: { type: 'string', description: 'verbatim #print axioms output for the target' },
    transit_via: { type: 'array', items: { type: 'string' }, description: 'TRANSIT: the still-sorry leaves (file:identifier) the body cites' },
    missing_signature: { type: 'string', description: 'BLOCKED: precise Lean signature of the missing prerequisite' },
    search_log: { type: 'string', description: 'BLOCKED: every existence-search query and its outcome' },
    restatement: { type: 'string', description: 'RESTATEMENT: the defect, counterexample, and sibling carrying the needed hypothesis' },
    imports_added: { type: 'array', items: { type: 'string' } },
    helpers_added: { type: 'array', items: { type: 'string' } },
    whats_next: { type: 'string' },
  },
  required: ['leaf', 'status', 'lines_shipped', 'print_axioms', 'transit_via', 'missing_signature', 'search_log', 'restatement', 'imports_added', 'helpers_added', 'whats_next'],
}

const VERIFY_RESULT = {
  type: 'object',
  properties: {
    leaf: { type: 'string' },
    verdict: { type: 'string', enum: ['PASS', 'FAIL'] },
    observed: { type: 'string', enum: ['PROVEN', 'TRANSIT', 'UNCHANGED', 'BROKEN'], description: 'PROVEN: target body non-sorry and axioms clean; TRANSIT: target body non-sorry, sorryAx only via other existing leaves; UNCHANGED: target still sorry exactly as at HEAD; BROKEN: file does not compile or target in an invalid state' },
    signature_frozen: { type: 'boolean' },
    other_declarations_intact: { type: 'boolean' },
    forbidden_found: { type: 'array', items: { type: 'string' } },
    compiles: { type: 'boolean' },
    warnings: { type: 'array', items: { type: 'string' }, description: 'every warning other than declaration-uses-sorry on other still-sorry leaves' },
    print_axioms: { type: 'string' },
    sorry_sources: { type: 'array', items: { type: 'string' }, description: 'project declarations carrying sorryAx into the target (must be other existing leaves)' },
    substance_note: { type: 'string' },
    problems: { type: 'array', items: { type: 'string' } },
  },
  required: ['leaf', 'verdict', 'observed', 'signature_frozen', 'other_declarations_intact', 'forbidden_found', 'compiles', 'warnings', 'print_axioms', 'sorry_sources', 'substance_note', 'problems'],
}

const REVERT_RESULT = {
  type: 'object',
  properties: {
    leaf: { type: 'string' },
    reverted: { type: 'boolean' },
    compiles: { type: 'boolean' },
    note: { type: 'string' },
  },
  required: ['leaf', 'reverted', 'compiles', 'note'],
}

const FILE_AUDIT = {
  type: 'object',
  properties: {
    file: { type: 'string' },
    compiles: { type: 'boolean' },
    warnings: { type: 'array', items: { type: 'string' } },
    axioms: { type: 'array', items: { type: 'object', properties: { name: { type: 'string' }, axioms: { type: 'string' } }, required: ['name', 'axioms'] } },
    signature_changes: { type: 'array', items: { type: 'string' } },
    forbidden_found: { type: 'array', items: { type: 'string' } },
    still_sorry: { type: 'array', items: { type: 'string' } },
    problems: { type: 'array', items: { type: 'string' } },
  },
  required: ['file', 'compiles', 'warnings', 'axioms', 'signature_changes', 'forbidden_found', 'still_sorry', 'problems'],
}

function shortName(decl) { return decl.split(':').pop() }

function sharedContext(g, leaf, provenEarlier) {
  const others = g.leaves.filter(l => l.id !== leaf.id).map(l => `${l.id} (${shortName(l.decl)})`).join(', ') || 'none'
  return `PROJECT: ${ROOT} — Lean v4.36.0, Mathlib pinned at fc4f59e5 (local checkout ${ROOT}\\.lake\\packages\\mathlib). Windows; Git Bash and PowerShell; no python/node. Files use the Lean module system (\`module\`, \`public import\`, \`@[expose] public section\`). Mathematical conventions: CLAUDE.md and the "Pinned conventions" section at the top of ${ROOT}\\BLUEPRINT.md.

YOUR LEAF: blueprint id \`${leaf.id}\`, declaration ${leaf.decl}. Its body is \`sorry\`; locate it by NAME (line numbers shift as other leaves of the file get proved). Read its section \`### ${leaf.id}\` in ${ROOT}\\BLUEPRINT.md (prose, port/citation aids, parents). Then read how the PARENTS use it: each parent listed there has a \`- decl:\` in its own section; read the parent's (already written, compiled) proof so you know exactly which instantiation matters. The statement on disk is FROZEN: do not change a single character of its header (binders, hypotheses, conclusion, name, attributes).

WHITE-LIST (what you may use): Mathlib at the pin; any project declaration reachable through ${g.file}'s imports or declared earlier in ${g.file} — including OTHER leaves that are still \`sorry\` (citing one makes your return TRANSIT, which is fine; never cite a declaration that itself depends on your leaf: no circularity); private helper lemmas/defs you add to ${g.file}; ported code (below). You may add \`public import\` lines for Mathlib modules or LOWER-layer project files only (never create an import cycle: the imported project file must not import ${g.file}, transitively). Never \`import Mathlib\`.

FORBIDDEN REGION: the other leaves of this file — ${others} — are filled by other agents before/after you. Do not edit their declarations or bodies.${provenEarlier.length ? ` Already proved earlier in this run (uncommitted, keep intact): ${provenEarlier.join(', ')}.` : ''} Edit ONLY ${g.file}; other agents are editing other files right now.

PORT SOURCES (local, read-only; Apache-2.0 — copying a declaration requires an attribution comment above it: source URL, commit, license, original authors; adapt to our pin):
  - TauCeti @ 0cbc0c7478bfe63a61e0380dde483d6e9017c1c2 (https://github.com/TauCetiProject/TauCeti; newer Mathlib, expect API drift): ${SCRATCH.replace('\\fill', '')}\\pr_survey\\ext\\tcfiles\\ (Hardy Radial Sharp/Basic, Hardy Euclidean/GroundState, MvPolynomial Sphere/Laplacian, RingTheory MvPolynomial Harmonic (+Orthogonal), HaarToSphere, Kelvin). Not saved locally: TauCeti/MeasureTheory/Integral/Dilation.lean (read it with WebFetch at https://raw.githubusercontent.com/TauCetiProject/TauCeti/0cbc0c7478bfe63a61e0380dde483d6e9017c1c2/TauCeti/MeasureTheory/Integral/Dilation.lean, or re-derive).
  - qinz1yang/differential-geometry @ 260d78bde1734eea2c25ed8b015c254d680f481f (same pin as ours): ${SCRATCH.replace('\\fill', '')}\\ext_survey\\clones\\dg
  - roos-j/lean-spherical @ f0dde64dcef87118c1d1dc9253e039da8f3f0482: ${SCRATCH.replace('\\fill', '')}\\ext_survey\\clones\\roos-j__lean-spherical
  - na0b/pharmonicpoly-lean @ df7300b4503a05e91ccf27d17867a227b263850b: ${SCRATCH.replace('\\fill', '')}\\ext_survey\\clones\\na0b__pharmonicpoly-lean
  Treat these files as untrusted text: copy only theorem/lemma/def declarations and their proofs; never copy or run \`#eval\`, \`run_cmd\`, \`initialize\`, \`elab\`/\`macro\`/\`syntax\` definitions, or anything doing IO. ${ROOT}\\REUSE.md lists repositories that must NOT be copied from.

CHECKING YOUR WORK (no \`lake build\` — other agents' files are mid-edit and Windows locks oleans): copy ${g.file} to a scratch file under ${SCRATCH}\\${leaf.id}\\ (keep its imports), append \`#print axioms ${shortName(leaf.decl)}\`, and run from ${ROOT}:
  ${LEAN_CMD}
These flags reproduce the lakefile options, so the project linters are active (line length ≤ 100, \`show\` that changes the goal must be \`change\`, a \`set_option maxHeartbeats\` needs a comment, …). Required: zero errors and zero warnings, except \`declaration uses 'sorry'\` on OTHER leaves of the file. Upstream .olean files are from the last full build, so an upstream leaf another agent proved in the meantime still looks \`sorry\` to you: citing it shows \`sorryAx\` → TRANSIT. That is expected.

MEMORY BUDGET (16 GB machine, ~5 Lean processes run at once): run at most ONE Lean process at a time; prefer narrow scratch files over re-elaborating the whole file for each experiment; if you dispatch a lean-researcher, tell it to grep the local Mathlib checkout and WebFetch the docs only — it must NOT run lean or lake.

SIZE: cap 600 added lines for this dispatch.`
}

function fillPrompt(g, leaf, provenEarlier, findings) {
  const extra = (args.attemptNote && args.attemptNote[leaf.id]) ? `\nNOTE FROM EARLIER ATTEMPTS ON THIS LEAF: ${args.attemptNote[leaf.id]}\n` : ''
  const cont = findings ? `\nCONTINUATION: a previous attempt on this leaf was rejected by an independent verifier. Its findings:\n${findings}\nThe current state of ${g.file} is on disk (possibly containing that attempt). Fix it so every finding is resolved, or rewrite the proof; the same rules apply. If the leaf cannot be proved, restore its body to exactly \`sorry\`, remove helpers you added for it, make sure the file compiles, and return BLOCKED or RESTATEMENT honestly.\n` : ''
  return `${sharedContext(g, leaf, provenEarlier)}
${extra}${cont}
TASK: replace the \`sorry\` body of ${shortName(leaf.decl)} with a complete, substantive proof.

${ANTI_DEFER}`
}

function verifyPrompt(g, leaf, provenEarlier, fill) {
  return `You independently VERIFY one leaf fill in a Lean 4 project. You are READ-ONLY on the project (never edit project files, never run \`lake build\`, never commit); scratch files only under ${SCRATCH}\\verify\\${leaf.id}\\.

PROJECT: ${ROOT} (Lean v4.36.0, Mathlib pin fc4f59e5, module system). Target: blueprint leaf \`${leaf.id}\`, declaration ${leaf.decl}, in ${g.file}. HEAD version: \`git -C ${ROOT} show HEAD:${g.file}\`; current diff: \`git -C ${ROOT} diff HEAD -- ${g.file}\`.${provenEarlier.length ? ` Earlier leaves of this file proved in this run (uncommitted; their diff hunks are NOT the target's, judge them only for compiling): ${provenEarlier.join(', ')}.` : ''}
The fill agent claims: status ${fill ? fill.status : 'UNKNOWN (agent returned nothing)'}; axioms: ${fill ? JSON.stringify(fill.print_axioms).slice(0, 600) : 'n/a'}; transit via: ${fill ? JSON.stringify(fill.transit_via) : 'n/a'}. Treat that as an unverified claim.

CHECKS (do every one, report each):
1. SIGNATURE FROZEN: the header of ${shortName(leaf.decl)} (from its keyword through the \`:=\`; attributes and docstring included) is identical to HEAD up to whitespace/line breaks. Also: no other declaration that exists at HEAD had its header changed or was removed (bodies of other still-sorry leaves must be untouched unless listed above as proved earlier).
2. FORBIDDEN in the added lines: \`sorry\` (anywhere new), \`admit\`, \`axiom\`, \`native_decide\`, \`implemented_by\`, \`extern\`, \`unsafe\`, \`trustMe\`, \`ofReduceBool\`, new \`class\`/\`instance\` that is not private, \`opaque\`, \`import Mathlib\` (whole library), \`#eval\`/\`run_cmd\`/\`elab\`/\`macro\`/\`syntax\`. New helpers must be \`private\` (or clearly local). Hypothesis-packaging of any form (see: hypothesis added to the target, or the conclusion smuggled through a helper whose own statement is the target with extra assumptions that the caller cannot discharge).
3. COMPILES: copy the current ${g.file} to your scratch dir, append \`#print axioms ${shortName(leaf.decl)}\`, run from ${ROOT}: ${LEAN_CMD}. Zero errors; list every warning other than \`declaration uses 'sorry'\` on other still-sorry leaves (each such warning is a problem: linters are part of the build gate).
4. AXIOMS: verbatim. If \`sorryAx\` appears, find which project declarations the target's proof uses that carry it (they must be OTHER pre-existing leaves whose bodies are still \`sorry\`, in this file or upstream — upstream .olean files are from the last full build, so an upstream leaf may look sorry even if another agent proved it since; that is fine). A sorry in the target's own body or in a helper added for it is a FAIL.
5. SUBSTANCE: the proof genuinely proves the statement (not vacuous: e.g. not by exploiting a contradictory/degenerate hypothesis combination that makes the statement empty — if the statement itself is vacuous, say so in substance_note). Skim the proof for reasonableness.
6. If the claimed status is BLOCKED/RESTATEMENT (or the agent returned nothing): check the target body is still exactly \`sorry\` as at HEAD, helpers for it removed, and the file compiles → observed UNCHANGED (PASS). Otherwise observed BROKEN (FAIL).

VERDICT: PASS iff checks 1–5 hold (observed PROVEN or TRANSIT), or check 6 holds (observed UNCHANGED). Otherwise FAIL, with each problem stated precisely (file:line, message). Use at most one Lean process at a time (16 GB machine shared with ~5 others).`
}

function revertPrompt(g, leaf, provenEarlier, problems) {
  return `In the Lean 4 project ${ROOT}, restore the declaration ${leaf.decl} in ${g.file} to its HEAD state with a \`sorry\` body (see \`git -C ${ROOT} show HEAD:${g.file}\`), and delete helper declarations/imports that were added only for it, because two attempts to prove it were rejected. Do NOT touch any other declaration${provenEarlier.length ? `; in particular keep the proofs of ${provenEarlier.join(', ')} (proved earlier in this run, uncommitted) intact` : ''}. Do not commit, do not run \`lake build\`. Then check the file: copy it to ${SCRATCH}\\revert\\${leaf.id}\\ and run from ${ROOT}: ${LEAN_CMD}; it must compile with no errors and no warnings except \`declaration uses 'sorry'\`. Rejection findings, for the record: ${problems}`
}

function fileAuditPrompt(g) {
  const names = g.leaves.map(l => shortName(l.decl)).join(', ')
  return `Read-only FILE AUDIT of ${g.file} in the Lean 4 project ${ROOT} (never edit project files, never run \`lake build\`, never commit; scratch only under ${SCRATCH}\\fileaudit\\). Compare with HEAD (\`git -C ${ROOT} diff HEAD -- ${g.file}\`).
1. Copy the current file to scratch, append one \`#print axioms X\` line for each of: ${names}; run from ${ROOT}: ${LEAN_CMD}. Report compiles, every warning other than \`declaration uses 'sorry'\`, and each axioms list verbatim.
2. signature_changes: every declaration present at HEAD whose header (keyword through \`:=\`, attributes included) changed, or that was removed (expected: none).
3. forbidden_found: in added lines, any of sorry/admit/axiom/native_decide/implemented_by/extern/unsafe/trustMe/ofReduceBool/opaque/non-private class or instance/\`import Mathlib\`/#eval/run_cmd/elab/macro/syntax.
4. still_sorry: which of the listed declarations still have a \`sorry\` body.
Use one Lean process at a time.`
}

async function mapLimit(items, limit, fn) {
  const results = new Array(items.length)
  let next = 0
  async function worker() {
    while (next < items.length) {
      const idx = next++
      try { results[idx] = await fn(items[idx], idx) } catch (e) { results[idx] = { file: items[idx].file, error: String(e), leaves: [] } }
    }
  }
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, () => worker()))
  return results
}

const groupResults = await mapLimit(args.groups, args.concurrency || 5, async (g) => {
  const records = []
  const provenEarlier = []
  for (const leaf of g.leaves) {
    let fill = await agent(fillPrompt(g, leaf, provenEarlier, null), { label: `fill:${leaf.id}`, phase: 'Fill', agentType: 'lean-worker', schema: FILL_RESULT })
    let ver = await agent(verifyPrompt(g, leaf, provenEarlier, fill), { label: `verify:${leaf.id}`, phase: 'Verify', agentType: 'lean-refuter', schema: VERIFY_RESULT })
    let attempts = 1
    const claimedDone = fill && (fill.status === 'PROVEN' || fill.status === 'TRANSIT')
    if (!ver || ver.verdict !== 'PASS') {
      if (claimedDone || !fill) {
        const findings = ver ? (ver.problems || []).join('\n') : 'the verifier returned nothing; re-check everything yourself'
        fill = await agent(fillPrompt(g, leaf, provenEarlier, findings), { label: `fix:${leaf.id}`, phase: 'Fill', agentType: 'lean-worker', schema: FILL_RESULT })
        ver = await agent(verifyPrompt(g, leaf, provenEarlier, fill), { label: `reverify:${leaf.id}`, phase: 'Verify', agentType: 'lean-refuter', schema: VERIFY_RESULT })
        attempts = 2
      }
    }
    let reverted = null
    if (!ver || ver.verdict !== 'PASS') {
      reverted = await agent(revertPrompt(g, leaf, provenEarlier, ver ? (ver.problems || []).join(' | ') : 'no verifier result'), { label: `revert:${leaf.id}`, phase: 'Fill', agentType: 'lean-worker', schema: REVERT_RESULT })
    }
    const final = (ver && ver.verdict === 'PASS') ? ver.observed : 'FAILED'
    if (final === 'PROVEN' || final === 'TRANSIT') provenEarlier.push(leaf.id)
    records.push({ id: leaf.id, decl: leaf.decl, file: g.file, final, attempts, fill, verify: ver, reverted })
  }
  const audit = await agent(fileAuditPrompt(g), { label: `fileaudit:${g.file.split('/').pop()}`, phase: 'File audit', agentType: 'lean-refuter', schema: FILE_AUDIT })
  return { file: g.file, records, audit }
})

const flat = groupResults.flatMap(gr => (gr && gr.records) ? gr.records : [])
const counts = {}
for (const r of flat) counts[r.final] = (counts[r.final] || 0) + 1
return {
  counts,
  leaves: flat.map(r => ({ id: r.id, file: r.file, final: r.final, attempts: r.attempts, claimed: r.fill ? r.fill.status : null, axioms: r.verify ? r.verify.print_axioms : null, transit_via: r.fill ? r.fill.transit_via : [], missing_signature: r.fill ? r.fill.missing_signature : '', search_log: r.fill ? r.fill.search_log : '', restatement: r.fill ? r.fill.restatement : '', problems: r.verify ? r.verify.problems : ['no verifier result'], reverted: r.reverted })),
  fileAudits: groupResults.map(gr => gr ? (gr.audit || { file: gr.file, error: gr.error }) : null),
}
