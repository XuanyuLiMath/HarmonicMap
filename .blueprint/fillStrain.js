export const meta = {
  name: 'fill-strain-leaves',
  description: 'Prove the linear-algebra and scalar leaves of the strain inequality in scratch files, one agent per leaf group',
  phases: [{ title: 'Fill', detail: 'lean-worker per leaf group, three at a time, each in its own scratch folder' }],
}

// args: { concurrency: number, scratch: string, tasks: [{ key, file, imports, leaves: [names], hint }] }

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

const RESULT = {
  type: 'object',
  properties: {
    leaves: { type: 'array', items: { type: 'object', properties: {
      leaf: { type: 'string' }, status: { type: 'string', enum: ['PROVEN', 'BLOCKED', 'RESTATEMENT'] },
      print_axioms: { type: 'string' }, note: { type: 'string', description: 'BLOCKED: missing signature and query log; RESTATEMENT: the defect with a counterexample; PROVEN: one line on the method' } },
      required: ['leaf', 'status', 'print_axioms', 'note'] } },
    proof_file: { type: 'string', description: 'absolute path of the final scratch file, which compiles without errors, warnings or sorry' },
    extra_imports: { type: 'array', items: { type: 'string' }, description: 'Mathlib modules needed beyond the given imports' },
  },
  required: ['leaves', 'proof_file', 'extra_imports'],
}

async function mapLimit(items, limit, fn) {
  const results = new Array(items.length); let next = 0
  async function worker() { while (next < items.length) { const i = next++; try { results[i] = await fn(items[i]) } catch (e) { results[i] = { key: items[i].key, error: String(e) } } } }
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, () => worker()))
  return results
}

phase('Fill')
return await mapLimit(args.tasks, args.concurrency || 3, async (t) => {
  const dir = `${args.scratch}/${t.key}`
  const r = await agent(`PROJECT: D:/27621/lean/HarmonicMap, Lean v4.36.0, Mathlib v4.36.0 (local checkout .lake/packages/mathlib). Windows, Git Bash and PowerShell, no python. Mathematical source: main.tex, lines cited in the docstrings.

YOUR LEAVES: ${t.leaves.join(', ')} in ${t.file}. Each has the body \`sorry\` on disk. The statements are FROZEN: prove them exactly as written.

WHERE TO WORK (this replaces any instruction below about editing the leaf's file): do NOT edit any file of the project, do NOT run \`lake build\`, do NOT commit. Other agents work at the same time. Create the folder ${dir} and work only there. Write a file ${dir}/Proof.lean that starts with
${t.imports.map(i => 'import ' + i).join('\n')}
followed by the \`open\` lines of the original file, \`namespace HarmonicMap\`, your private helper lemmas, the leaves with statements copied character by character but with a prime added to the NAME (the originals are visible through the import or on disk, so the primed copy avoids a clash), \`end HarmonicMap\`, and \`#print axioms HarmonicMap.<name>'\` for each. The proof must not use the unprimed \`sorry\` version of any leaf.
COMPILE with, from D:/27621/lean/HarmonicMap:
  LEAN_NUM_THREADS=1 lake env lean -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3 ${dir}/Proof.lean
One Lean process at a time, narrow imports, never \`import Mathlib\`: the machine has 16 GB and four processes share it. Give each compile a timeout of two minutes; if a tactic is slow, isolate it with \`sorry\` elsewhere while developing. Lines at most 100 characters. No \`native_decide\`.

HINT (from the author of the statements; check it, do not trust it): ${t.hint}

${ANTI_DEFER}

Your final answer is the structured result. The proof file must compile with zero errors, zero warnings and no \`sorry\`, and each \`#print axioms\` must show only propext, Classical.choice, Quot.sound.`,
    { label: `fill:${t.key}`, phase: 'Fill', agentType: 'lean-worker', schema: RESULT })
  return { key: t.key, result: r }
})
