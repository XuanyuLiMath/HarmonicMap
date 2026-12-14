export const meta = {
  name: 'blueprint-stage-g-glue',
  description: 'Write the decomposition proof (glue) of every non-leaf node of the main_n4 blueprint from its children; one lean-worker per file, nodes within a file in top-down order',
  phases: [{ title: 'Glue', detail: 'lean-worker per file group (serial within a file)' }],
}

// args: { concurrency: number, context: string, groups: [{ file, nodes: [{ id, decl, sketch, children: [{ id, decl }] }] }] }

const GLUE_CONTRACT = `You are a glue agent in the blueprint phase. Your job: replace ONE
non-leaf node's \`:= sorry\` with its DECOMPOSITION PROOF — assembling it
from its CHILDREN (which already exist on disk as declarations; some
still have \`sorry\` bodies — that is fine, cite them by name and your
\`#print axioms\` will transit their \`sorryAx\`). You do NOT prove the
children. You do NOT prove genuine math leaves.

NO-ASSUMPTION PRINCIPLE (BLOCKING — every line of proof): every Mathlib
lemma you cite verified IN THIS DISPATCH (WebFetch the mathlib4 docs or
grep a local checkout); every project identifier (each child, each base
infra lemma) verified by Read/grep on its file — open it and confirm
the EXACT signature before relying on it. Never cite from memory.

EXISTENCE SEARCH before any "missing" claim: \`exact?\`/\`apply?\`/\`rw?\`/
\`simp?\` at the proof point via \`lake env lean\`; widen imports + grep
≥3 name variants + the type-shape; \`#leansearch\`/\`#loogle\` in a scratch
(LeanSearchClient is a project dep). Log every query; a "missing" with
no log is rejected.

ABSOLUTE PROHIBITION ON HYPOTHESIS-PACKAGING (worst violation —
auto-revert + LIED): never add a hypothesis to the node's signature
whose type matches (or trivially destructures to) the conclusion and
return it. You generally add NO hypotheses at all — the signature is
fixed by the blueprint. If you believe the signature is missing a
genuine hypothesis a child should supply, do NOT add it silently:
return SIGNATURE DEFECT (below).

THREE HONEST EXITS if you cannot write the glue:
  - BLOCKED (missing child): the children do NOT suffice. Return the
    precise Lean signature of the missing child + the existence-search
    log. The orchestrator adds it as a new node, materialises it, and
    re-dispatches you.
  - LEAF: this node's combination is itself GENUINE mathematical
    content (not mere composition of children). Say so with a one-line
    mathematical reason; leave the \`sorry\`. The orchestrator reclassifies
    it as a genuine-math leaf for /fill.
  - SIGNATURE DEFECT: a child's on-disk signature does not provide what
    this node needs (a dropped or mis-stated hypothesis — e.g. a free
    family quantifier with no constraining hypothesis). Name the child
    (file:identifier) and the precise hypothesis it is missing. Do NOT
    work around it by adding a hypothesis to YOUR node.

YOU MAY (and are encouraged to) dispatch the READ-ONLY research
specialist \`subagent_type: lean-researcher\` — to run an existence
search, enumerate candidate child lemmas, or probe a counterexample
(it returns evidence + a query log). You may NOT dispatch any agent
that WRITES files: all edits to this node's file are yours alone, and
you report one diff. A write sub-dispatch breaks the orchestrator's
per-file serialisation and audit chain.

You may freely add PRIVATE helper \`def\`/\`lemma\`/\`theorem\`-with-real-
proof and private Prop predicates INSIDE helpers (not on the node's
public signature) when they support the glue.

BUILD STAYS GREEN: zero errors, zero warnings on your file (narrow
\`set_option linter.X false in\` only when genuinely irrelevant). English
on disk. \`noncomputable\` where needed. No copyright header (esp.
Synthetic/). Do NOT commit — the orchestrator commits.

OUTPUT (≤200 words; code is on disk, do not echo it): status GLUED /
BLOCKED / LEAF / SIGNATURE-DEFECT; for GLUED — \`#print axioms <node>\`
verbatim (must transit only children's sorryAx + the standard three, no
new axioms); for the other exits — the precise signature/child/reason +
existence-search log; one-line "what's next" for the orchestrator.

Project rules: CLAUDE.md.`

const RESULT = {
  type: 'object',
  properties: {
    node: { type: 'string' },
    status: { type: 'string', enum: ['GLUED', 'BLOCKED', 'LEAF', 'SIGNATURE-DEFECT'] },
    print_axioms: { type: 'string', description: 'verbatim #print axioms output for GLUED' },
    children_used: { type: 'array', items: { type: 'string' } },
    missing_child_signature: { type: 'string', description: 'BLOCKED: precise Lean signature of the missing child (and intended file)' },
    defect: { type: 'string', description: 'SIGNATURE-DEFECT: child file:identifier and the missing hypothesis' },
    leaf_reason: { type: 'string' },
    search_log: { type: 'string' },
    imports_added: { type: 'array', items: { type: 'string' } },
    whats_next: { type: 'string' },
  },
  required: ['node', 'status', 'print_axioms', 'children_used', 'missing_child_signature', 'defect', 'leaf_reason', 'search_log', 'imports_added', 'whats_next'],
}

async function mapLimit(items, limit, fn) {
  const results = new Array(items.length)
  let next = 0
  async function worker() {
    while (next < items.length) {
      const idx = next++
      try { results[idx] = await fn(items[idx], idx) } catch (e) { results[idx] = [{ node: items[idx].file, error: String(e) }] }
    }
  }
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, () => worker()))
  return results
}

phase('Glue')
const groupResults = await mapLimit(args.groups, args.concurrency || 4, async (g) => {
  const out = []
  for (const n of g.nodes) {
    const kids = (n.children && n.children.length)
      ? n.children.map(c => `  - ${c.id} → ${c.decl}`).join('\n')
      : `  (listed in the \`- children:\` field of \`### ${n.id}\` in D:\\27621\\lean\\HarmonicMap\\BLUEPRINT.md; each child's \`- decl:\` line in its own \`### <child-id>\` section gives file:identifier — read them all, and use NO other project lemma beyond these children and Mathlib)`
    const prompt = `${args.context}

Node: ${n.decl} (read it on disk) — blueprint id ${n.id}
Children (cite by name — each is a real on-disk declaration, some
still \`sorry\`; that is fine):
${kids}
Proof sketch: ${n.sketch ? n.sketch : `read the \`- sketch:\` field of the section \`### ${n.id}\` in D:\\27621\\lean\\HarmonicMap\\BLUEPRINT.md (the section also lists the children and parents).`}

Task: replace this node's \`:= sorry\` with a SUBSTANTIVE proof that
uses ONLY its children (cite them by name — your \`#print axioms\`
will transit their \`sorryAx\`, which is EXPECTED) + basic Lean/Mathlib
glue. Do NOT prove the children. Do NOT add hypotheses to the
signature. Three honest exits if you cannot write the glue:
  - BLOCKED (missing child): the children do NOT suffice — return
    the precise Lean signature of the child that is missing (with
    existence-search log). The decomposition is insufficient.
  - LEAF: this node's "combination" is itself genuine mathematical
    content, not mere composition — it should be a genuine-math leaf.
    Say so; leave its \`sorry\`.
  - SIGNATURE DEFECT: a child's on-disk signature does not provide
    what this node needs (a dropped/mis-stated hypothesis). Name the
    child and the precise hypothesis it is missing.

${n.hint ? `Hint: ${n.hint} holds a proof of exactly this statement (as an \`example\`/test theorem) that an auditor compiled from these children with \`lake env lean\`. Read it first; adapt it into the node's body (verify it still compiles in place) rather than re-deriving.\n\n` : ''}File discipline: you edit ONLY ${g.file} (the node's file); other glue agents edit OTHER files concurrently, so never touch another project file. If the glue needs a child declared in a file not yet imported, add the \`public import\` to ${g.file} (no import cycles: check the child's file does not import ${g.file}). Do NOT run \`lake build\` (another agent may be mid-edit on a file you import; the orchestrator runs the full build after this sweep). Check your work like this, from the project root: copy ${g.file} to a scratch file under C:\\Users\\27621\\AppData\\Local\\Temp\\claude\\s\\815524904363\\scratchpad\\stageG\\${n.id}\\ (keep its imports), append \`#print axioms ${n.decl.split(':').pop()}\` at the end, and run \`lake env lean <that scratch file>\` (it elaborates against the existing oleans; child signatures do not change during this sweep). Zero errors, zero warnings other than the expected \`declaration uses 'sorry'\` on OTHER (leaf) declarations of the file. Never \`import Mathlib\`.

${GLUE_CONTRACT}`
    const r = await agent(prompt, { label: `glue:${n.id}`, phase: 'Glue', agentType: 'lean-worker', schema: RESULT })
    out.push(r || { node: n.id, status: 'BLOCKED', error: 'no result' })
  }
  return out
})
const flat = groupResults.flat()
const counts = {}
for (const r of flat) counts[r.status || 'ERROR'] = (counts[r.status || 'ERROR'] || 0) + 1
log(`glue: ${JSON.stringify(counts)}`)
return { counts, results: flat }
