export const meta = {
  name: 'blueprint-stage-d-audit',
  description: 'Audit the main_n4 blueprint on the on-disk signatures: citations, dependency sufficiency (two lenses), adversarial and degeneracy checks, completeness',
  phases: [{ title: 'Audit', detail: 'lean-refuter per (batch × mode/lens)' }],
}

// args: { concurrency: number, tasks: [{ key, mode, lens, nodes: [{id, decl, status, children, sketch, parents}] }], context: string }

const VERDICT = {
  type: 'object',
  properties: {
    verdicts: {
      type: 'array',
      items: {
        type: 'object',
        properties: {
          node: { type: 'string', description: 'node id audited' },
          verdict: { type: 'string', enum: ['PASS', 'FAIL', 'STRUCTURAL-FAIL'] },
          severity: { type: 'string', enum: ['BLOCKING', 'ADVISORY', 'NONE'] },
          kind: { type: 'string', description: 'e.g. missing-child, false-statement, vacuous-binder, free-family, degenerate-instantiation, citation-mismatch, omitted-node, signature-defect, cosmetic' },
          witness: { type: 'string', description: 'falsifiable witness: counterexample / missing lemma statement / mismatching signature; for PASS: what was checked and the proof outline' },
          proposed_fix: { type: 'string', description: 'precise fix (new child Lean signature, added hypothesis, corrected citation); empty for PASS' },
          lean_checked: { type: 'boolean', description: 'true if a Lean scratch was run to confirm the witness / PASS' },
        },
        required: ['node', 'verdict', 'severity', 'kind', 'witness', 'proposed_fix', 'lean_checked'],
      },
    },
    notes: { type: 'string' },
  },
  required: ['verdicts', 'notes'],
}

const MODE_TEXT = {
  citation: `MODE: CITATION VERIFICATION (D.1). For each base node (infra / port) in the batch: open the cited declaration (project file, or the ported source snapshot / Mathlib checkout at .lake/packages/mathlib), extract its ACTUAL signature (read the body for project infra), and compare it with what its parents need (read each parent's on-disk signature and its BLUEPRINT.md proof sketch). Allowed differences: namespace, variable names, universe polymorphism. Disallowed: a stronger hypothesis, a weaker conclusion, a different statement. A mismatch or a missing declaration is BLOCKING.`,
  dependency: `MODE: DEPENDENCY SUFFICIENCY (D.2). For each non-leaf node in the batch: read the node's ON-DISK signature (decl pointer) and the ON-DISK signature of EVERY listed child. Treat the children as hypotheses and attempt a proof of the node using ONLY the children plus basic glue (rfl, propositional logic, linarith/ring/field_simp, standard Mathlib facts about integrals, sums, inner products, continuity, typeclass machinery). PASS = give the proof outline, citing which child discharges which step (preferably test-elaborate it in a scratch with the children as sorried axioms). FAIL = name the missing lemma with its PRECISE Lean signature (BLOCKING). STRUCTURAL-FAIL = the decomposition is wrong (BLOCKING). A child whose on-disk hypotheses cannot be discharged from the node's hypotheses is a SIGNATURE DEFECT (BLOCKING).`,
  adversarial: `MODE: ADVERSARIAL (D.3). For each node in the batch, try to make the ON-DISK statement false, vacuous or surprising: degenerate dimensions (d = 0 (S⁰ = {±1}), d = 1, k = 0, finrank E = 0 or 1), trivial/empty domains, incomplete or infinite-dimensional targets (Bochner integral = 0 when the target is not complete), junk values (homExt at 0, division by zero, Real.sqrt/inv conventions, 'deriv' of non-differentiable functions = 0, 'fderiv' junk), measure-theoretic edges (non-integrable functions integrate to 0; sphereMeasure is normalized; toSphere vs sphereMeasure), sign/normalization conventions (Mathlib Δ is non-positive; gradNormSq is a Hilbert–Schmidt square; λ_j = j(j+d−1)). When you find a counterexample, BUILD it and RUN it in a Lean scratch if feasible. FALSE statement = BLOCKING with the witness and the minimal added hypothesis that fixes it (it must be dischargeable at every call site — check the parents).`,
  degeneracy: `MODE: DEGENERACY / VACUITY (D.3b). For each node in the batch ask: (1) VACUOUS BINDER — is any hypothesis trivially satisfiable or implied by the types, so it constrains nothing, or is the conclusion trivially true (e.g. both sides 0 because an integral silently vanishes)? (2) FREE FAMILY QUANTIFIER — is a function/data argument universally quantified with no hypothesis tying it to the object it must denote, so a bad instance satisfies the binders but breaks the conclusion? (3) DEGENERATE INSTANTIATION — at the ACTUAL call site(s) (read the parents' sketches and the final use: d = k = 3, the identity link u(ξ) = ξ on S³, a nonconstant stable harmonic link, sphereMeasure normalized), does the statement collapse (an operator that vanishes, an integral that is 0 for type reasons, a bound holding only because both sides are 0)? Report BLOCKING with the witness; otherwise PASS listing what you checked.`,
  completeness: `MODE: COMPLETENESS / OMISSION (D.3a). Walk the whole tree top-down from the headline main_n4 (read BLUEPRINT.md and the on-disk signatures). For each non-leaf node, given its goal and its listed children, name any ABSENT necessary child / sibling / prerequisite (a step the sketch silently assumes, a hypothesis no child provides, an integrability / smoothness / measurability side condition, a convention bridge such as homExt u = u on the sphere or toSphere ↔ sphereMeasure). Each omission is BLOCKING with the precise Lean signature of the missing node. Also flag leaves that are actually unprovable as stated (BLOCKING) and orphan nodes (ADVISORY). Report one verdict per non-leaf node you examined (PASS when complete).`,
}

const LENS_TEXT = {
  logical: 'LENS: logical sufficiency — does every step of the intended proof follow from the children exactly as stated on disk (hypotheses, quantifiers, coercions, which measure, which function — homExt u vs u, ξ : sphere vs E)?',
  quantitative: 'LENS: quantitative / degenerate-boundary — constants, exponents, normalizations (sphereMeasure total mass 1, finrank E = d + 1, λ_j = j(j+d−1), h = (d−1)²/4), integrability and finiteness side conditions, and the degenerate cases d = 0, 1 and k = 0.',
  none: '',
}

const CONTRACT = `You are a read-only adversarial auditor (lean-refuter). You never edit project files, never commit, never prove the nodes. You may run Lean scratches ONLY under C:\\Users\\27621\\AppData\\Local\\Temp\\claude\\s\\815524904363\\scratchpad\\stageD\\<task key>\\ via \`lake env lean <file>\` from the project root D:\\27621\\lean\\HarmonicMap (import the needed HarmonicMap modules + narrow Mathlib modules; NEVER \`import Mathlib\`; the machine has 16 GB and other auditors compile concurrently — batch your checks into one scratch file and compile sparingly). Every FAIL carries a falsifiable witness; every PASS states what you checked. Verify every Mathlib/project name you rely on by grep (.lake/packages/mathlib, HarmonicMap/) — never from memory. Severity: BLOCKING (missing lemma, omitted node, citation mismatch, structural gap, false or vacuous or degenerate statement, signature defect), ADVISORY (cleaner framing, redundant child, cosmetic), NONE (PASS).`

async function mapLimit(items, limit, fn) {
  const results = new Array(items.length)
  let next = 0
  async function worker() {
    while (next < items.length) {
      const idx = next++
      try { results[idx] = await fn(items[idx], idx) } catch (e) { results[idx] = { key: items[idx].key, error: String(e) } }
    }
  }
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, () => worker()))
  return results
}

const DEFAULT_CONTEXT = `PROJECT: Lean 4 project at D:/27621/lean/HarmonicMap (Windows; Git Bash + PowerShell; no python). Lean v4.36.0, Mathlib v4.36.0 (commit fc4f59e5) at .lake/packages/mathlib. Goal: the smooth version of main.tex th:main for n = 4 (headline HarmonicMap/Statement.lean:HarmonicMap.main_n4, FROZEN statements), through link_of_homogeneous (main.tex l.258–271) and link_classification_d3 (eq:defect, lem:pairs eq:all, pr:low d = 3). BLUEPRINT.md is the proof-tree index: every node has a decl pointer to its ON-DISK declaration (the single source of the signature), a status (leaf = genuine-math leaf with sorry body; pending = non-leaf whose glue will be written from its children; infra = proven project/ported code), parents, children and a proof sketch. Pinned conventions (BLUEPRINT.md header): Mathlib Δ (non-positive); gradNormSq f x = Σᵢ ‖Df(x) eᵢ‖² over stdOrthonormalBasis; extrinsic sphere calculus via homExt u x = u(‖x‖⁻¹•x); C^∞ = ContDiff ℝ ∞ (open scoped ContDiff), never ω; integrals over S^d use the normalized sphereMeasure (probability measure); raw polar coordinates use volume.toSphere / volumeIoiPow; F-valued Bochner integrals need a complete target ([FiniteDimensional ℝ F]); h = hShift d = (d−1)²/4. Paper: main.tex (read the cited lines). External sources: REUSE.md.`
phase('Audit')
const tasks = args.tasks
const results = await mapLimit(tasks, args.concurrency || 4, async (t) => {
  const nodeList = t.ids ? t.ids.map(id => `- ${id}  (read its section \`### ${id}\` in BLUEPRINT.md: decl pointer, status, parents, children, sketch)`).join('\n') : t.nodes.map(n => `- ${n.id} | decl: ${n.decl} | status: ${n.status} | parents: [${(n.parents || []).join(', ')}] | children: [${(n.children || []).join(', ')}]${n.sketch ? ` | sketch: ${n.sketch}` : ''}`).join('\n')
  const prompt = `${args.context || DEFAULT_CONTEXT}

${MODE_TEXT[t.mode]}
${LENS_TEXT[t.lens || 'none']}

NODES IN THIS BATCH (read each on disk via its decl pointer; BLUEPRINT.md has prose and sketches):
${nodeList}

${CONTRACT}

Return one verdict per node in the batch (completeness mode: one per non-leaf node examined, plus any omission findings).`
  const r = await agent(prompt, { label: `audit:${t.key}`, phase: 'Audit', agentType: 'lean-refuter', schema: VERDICT })
  return { key: t.key, mode: t.mode, lens: t.lens || 'none', result: r }
})

const blocking = []
for (const r of results) {
  if (!r || !r.result) continue
  for (const v of r.result.verdicts) if (v.severity === 'BLOCKING') blocking.push({ task: r.key, ...v })
}
log(`audit done: ${results.length} tasks, ${blocking.length} BLOCKING`)
return { blockingCount: blocking.length, blocking, results }
