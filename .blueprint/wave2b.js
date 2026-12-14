export const meta = {
  name: 'blueprint-stage-c-wave2b',
  description: 'Stage C wave 2b: expand the four first-harmonic decomposition nodes of eq:defect (one lean-worker each)',
  phases: [{ title: 'Expand', detail: 'one lean-worker per pending node' }],
}

const CONTRACT = `You are a research / decomposition agent in the blueprint phase. You
write NO Lean PROOF code. You produce ONLY tree-structured data
(child id, Lean signature, prose, status, citation, proof sketch).
The orchestrator writes signatures into project files; you return them
as data.

NO-ASSUMPTION PRINCIPLE (BLOCKING — every line):
  You ASSUME NOTHING EXISTS. Every Mathlib lemma you cite must be
  verified IN THIS DISPATCH by WebFetch on
  https://leanprover-community.github.io/mathlib4_docs/<Path>.html
  (URL-encode as needed) or grep on a local Mathlib checkout. Do NOT
  cite from training-data memory — names you "remember" are wrong more
  often than right. Every project identifier (file:identifier) you cite
  must be verified IN THIS DISPATCH by Read/grep. If you cannot verify a
  needed citation in budget: DO NOT CITE — return the precise Lean
  signature you wished existed as a \`pending\` child. A truthful "could
  not verify X; here is the prerequisite" beats a confident false
  citation, which looks like progress, passes type-level checks, and
  explodes downstream.
  Red flags — verify or propose-as-prerequisite, never cite from
  intuition: "this should exist in Mathlib", "there must be a standard
  lemma", "I recall seeing this", "the obvious name is …".

EXISTENCE SEARCH BEFORE PROPOSING A \`pending\` "MISSING-INFRA" NODE
(dual of NO-ASSUMPTION): "I could not find it" ≠ "it does not exist". A
false "missing" node costs a whole fill cycle on infra that was already
there. Before proposing a missing child, SEARCH and report the queries:
grep \`HarmonicMap/\` by ≥3 name variants AND the type-shape
(search \`DECLS.ndjson\` when present); WebFetch the mathlib4 docs; use
the leansearch and Loogle web services for concept/type search. Report
the exact queries; a proposed missing node with no shown search is
unverified.

GENUINE-MATH-LEAF TEST: mark a child \`leaf\` (not decomposed) when its
proof is real mathematical content, not mere composition of further
children. When in doubt, decompose one more level; a node that turns
out to be pure composition gets its glue written in the sweep, a node
that is genuine content is a leaf for /fill.

FORBIDDEN: "out of scope" / "future work" / "too complex" / "Mathlib
gap" as a termination state (every leaf cites a verified path or is a
precise \`pending\`/\`leaf\` node); fictitious Mathlib names (grep/WebFetch
first); fictitious project identifiers (grep first); assuming a
hypothesis the parent "skips over" (every hypothesis must come from a
child); writing Lean PROOF code (this phase is signatures + prose;
proofs are the glue sweep + /fill).

MATH CHOICE: two non-equivalent decompositions / sign conventions →
surface "MATH CHOICE: <both options>"; the orchestrator decides
escalation.

OUTPUT (<400 words expansion; <800 top-level): structured per the
dispatch schema; citations with precise path + one-line existence
proof; pending children with precise Lean signature + prose (+ the
existence-search log if claimed MISSING); proof sketches (non-leaf
only) using ONLY children + standard glue.

Project rules: CLAUDE.md. No new class/axiom/sorry/admit; Synthetic
Prop predicates are \`def : Prop\` not \`class\`; allowed public-theorem
hypotheses per CLAUDE.md's soundness / headline-clean discipline only; never
name confidential planning docs (§7).`

const SCRATCH = 'C:\\Users\\27621\\AppData\\Local\\Temp\\claude\\s\\815524904363\\scratchpad'

const CONTEXT = `PROJECT: Lean 4 project at D:\\27621\\lean\\HarmonicMap (Windows; Git Bash + PowerShell; no python). Lean v4.36.0, Mathlib v4.36.0 (commit fc4f59e5) at .lake/packages/mathlib — grep it for every Mathlib citation.
The proof tree is in BLUEPRINT.md (read it first: conventions, definitions, every node with its decl pointer and status). Every node with a decl pointer is ALREADY DECLARED ON DISK (sorry body) — read the actual signature there. The project builds green.
Relevant on-disk files: HarmonicMap/Defs/{Calculus,Sphere,TangentMap,Link,RadialTest,GradInner,RoundHarmonics}.lean (definitions — frozen ones: Calculus, Sphere, TangentMap, Link), HarmonicMap/Port/Polar.lean (PROVEN port: HarmonicMap.integral_polar, integral_polar_prod, integrable_polar_prod, integral_ioiPow, integrable_ioiPow_iff, ...), HarmonicMap/Defs/LinkTestField.lean, HarmonicMap/Calculus/{HomExt,Harmonic,GradInner,Continuity}.lean, HarmonicMap/LinearAlgebra/Isometry.lean, HarmonicMap/Analysis/RadialHardy.lean, HarmonicMap/Sphere/{Measure,Moments,Polar,Green,RoundHarmonics,SpectralGap,Defect}.lean, HarmonicMap/Link/{RadialTest,Separation,JacobiForm,EqAll,Defect,AffineEnergy,Rigidity}.lean, HarmonicMap/Statement.lean (frozen).
Paper: main.tex (source of truth). REUSE.md: reuse survey; local clones of external repos: ${SCRATCH}\\ext_survey\\clones\\dg (qinz1yang/differential-geometry @260d78bd, SAME pin — HilbertSchmidt, Laplacian product/chain rules, Radial.lean fderiv_normalize_apply), ${SCRATCH}\\ext_survey\\clones\\roos-j__lean-spherical (toSphere O(d)-invariance), ${SCRATCH}\\ext_survey\\clones\\na0b__pharmonicpoly-lean (MvPolyLaplacian, GradientEuler), TauCeti files ${SCRATCH}\\pr_survey\\ext\\tcfiles\\ (radial Hardy + sharpness; harmonic polynomials, Fischer decomposition; sphere restriction + L2 completeness; polar coordinates). Mathlib PR #43604 (laplacian_comp_smul, not merged at pin).
To test-elaborate: write a scratch .lean in ${SCRATCH}\\stageC\\<your node id>\\ importing the needed project modules (e.g. \`import HarmonicMap.Sphere.Defect\`) plus narrow Mathlib modules and run \`lake env lean <file>\` FROM THE PROJECT ROOT. NEVER \`import Mathlib\` (6 min). The machine has 16 GB RAM and other agents compile concurrently: compile sparingly (batch your signatures into one scratch file). NEVER write into the project tree.
PINNED CONVENTIONS (BLUEPRINT.md header): Mathlib Δ (non-positive); gradNormSq = Σ‖Df eᵢ‖² (stdOrthonormalBasis); extrinsic sphere calculus via homExt; ∞ = C^∞ (open scoped ContDiff), never ω; normalized sphereMeasure for sphere integrals, raw volume.toSphere/volumeIoiPow for polar coordinates; F-valued Bochner integrals need a complete target, use [FiniteDimensional ℝ F] when integrating F-valued maps.
USER DIRECTIVE: check REUSE.md and search again before any infrastructure child; children dischargeable by existing or ported code must cite the source (repo@commit:file:decl, "port"); spherical-harmonic and polar-coordinate infrastructure must be GENERAL-d (general target where natural), reusable for d = 4, 5, 6.
REUSE EXISTING NODES: if an existing on-disk declaration of the tree (any decl in BLUEPRINT.md) is what you need, list it as a child by its node id with status "existing" — do not redeclare it.`


const SHARED = `SHARED NODES ALREADY ON DISK (reuse by node id with status "existing"; do NOT redeclare): isprobability-spheremeasure (HarmonicMap.isProbabilityMeasure_sphereMeasure), integrable-sphere-of-continuouson (HarmonicMap.integrable_sphere_of_continuousOn_homExt, Sphere/Measure.lean), continuous-sphere-restrict (HarmonicMap.continuous_sphere_restrict, Calculus/HomExt.lean, hypothesis ContinuousOn (homExt u) {0}ᶜ), contdiffon-homext-of-contdiffon (HarmonicMap.contDiffOn_homExt_of_contDiffOn), firstharmonic-apply (HarmonicMap.firstHarmonic_apply), firstharmonic-projection (HarmonicMap.firstHarmonic_projection: ∫ v = 0 and ∫⟪ξ,a⟫•v = ∫⟪ξ,a⟫•u), firstharmonic-residual-moments (∫ w = 0, ∫⟪ξ,a⟫•w = 0), firstharmonic-inner-residual-zero (∫⟪v, w⟫ = 0), sphere-inner-mean-zero, sphere-inner-moment, gradnormsq-add (HarmonicMap.gradNormSq_add), sphere-green-identity, laplacian-homext-linear, spectral-gap. Notation: ū = sphereAverage u, v = firstHarmonic u (a continuous linear map E →L F), w ξ = u ξ − ū − v ξ. Note homExt (fun η => u η − ū − v η) = fun x => homExt u x − ū − homExt (⇑v) x by rfl, and homExt (⇑v) x = ‖x‖⁻¹ • v x (linear). Sibling nodes of this wave are expanded IN PARALLEL by other agents: cite them as "existing" children rather than re-proving their content.`

const NODES = [
  { id: 'sphere-pythagoras', hint: `On disk: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.sphere_pythagoras. Expected to be PURE GLUE: ‖u‖² = ‖ū + v + w‖² pointwise = ‖ū‖² + ‖v‖² + ‖w‖² + 2⟪ū,v⟫ + 2⟪ū,w⟫ + 2⟪v,w⟫; integrate (integrability: continuous on the compact sphere subtype); ∫‖ū‖² = ‖ū‖² (probability measure); ∫⟪ū,v⟫ = ⟪ū, ∫v⟫ = 0 (integral_inner + firstharmonic-projection part 1); ∫⟪ū,w⟫ = 0 (firstharmonic-residual-moments part 1); ∫⟪v,w⟫ = 0 (firstharmonic-inner-residual-zero). Confirm (or add the precise missing child) and test-elaborate the glue. ${SHARED}` },
  { id: 'energy-split-firstharmonic', hint: `On disk: HarmonicMap/Sphere/Defect.lean:HarmonicMap.energy_split_firstHarmonic (E = d ∫‖v‖² + ∫|∇w|²). Route: homExt u = ū + homExt v + homExt w off 0 (rfl-level); the constant does not change fderiv, so gradNormSq (homExt u) = gradNormSq (homExt v + homExt w) (state a small reusable lemma if no Mathlib/project one exists: gradNormSq (fun x => c + f x) = gradNormSq f); gradnormsq-add gives |∇v|² + 2⟨∇v,∇w⟩ + |∇w|²; integrate; ∫|∇ homExt v|² = −∫⟪Δ homExt v, v⟫ = d∫‖v‖² (sphere-green-identity with f = g = v, laplacian-homext-linear with finrank = d + 1); ∫⟨∇ homExt v, ∇ homExt w⟩ = −∫⟪Δ homExt v, w⟫ = d∫⟪v, w⟫ = 0 (sphere-green-identity, laplacian-homext-linear, firstharmonic-inner-residual-zero). Smoothness of homExt v and homExt w: contdiffon-homext-of-contdiffon. Integrability of the gradient densities on the sphere: you may need a child (continuity of gradNormSq/gradInner of smooth maps off 0 — note Calculus/Continuity.lean has continuousOn_gradInner; gradNormSq f = gradInner f f may need a one-line bridge lemma). ${SHARED}` },
  { id: 'firstharmonic-residual-moments', hint: `On disk: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.firstHarmonic_residual_moments. Expected PURE GLUE: ∫ w = ∫u − ∫ū − ∫v = ū − ū − 0 (def sphereAverage, probability measure, firstharmonic-projection part 1, integral_sub with integrability); ∫⟪ξ,a⟫•w = ∫⟪ξ,a⟫•u − (∫⟪ξ,a⟫)•ū − ∫⟪ξ,a⟫•v = 0 (integral_smul_const, sphere-inner-mean-zero, firstharmonic-projection part 2). Confirm and test-elaborate. ${SHARED}` },
  { id: 'firstharmonic-inner-residual-zero', hint: `On disk: HarmonicMap/Sphere/RoundHarmonics.lean:HarmonicMap.firstHarmonic_inner_residual_zero (∫⟪v ξ, w ξ⟫ = 0). Orchestrator's suggested SHORT route (avoid double integrals): v is linear, v ξ = ∑ᵢ ⟪ξ, eᵢ⟫ • v eᵢ for an orthonormal basis eᵢ of E (OrthonormalBasis.sum_repr'/sum_inner_mul_inner), so ⟪v ξ, w ξ⟫ = ∑ᵢ ⟪v eᵢ, ⟪ξ, eᵢ⟫ • w ξ⟫; integrate (integral_finset_sum, integral_inner) to ∑ᵢ ⟪v eᵢ, ∫⟪ξ,eᵢ⟫•w⟫ = 0 by firstharmonic-residual-moments part 2. So children: firstharmonic-residual-moments (existing sibling) + integrability. Confirm and test-elaborate. ${SHARED}` },
]

const CHILD = {
  type: 'object',
  properties: {
    id: { type: 'string', description: 'kebab-case node id' },
    lean_name: { type: 'string', description: 'fully qualified Lean name' },
    lean_signature: { type: 'string', description: 'complete Lean statement (theorem/def header, no proof); empty for status existing' },
    intended_file: { type: 'string' },
    prose: { type: 'string' },
    status: { type: 'string', enum: ['existing', 'infra', 'mathlib', 'pending', 'pending-shared', 'leaf', 'port-leaf'] },
    citation: { type: 'string' },
    existence_search: { type: 'string' },
    elaborated: { type: 'boolean' },
  },
  required: ['id', 'lean_name', 'lean_signature', 'intended_file', 'prose', 'status', 'citation', 'existence_search', 'elaborated'],
}
const DEF = {
  type: 'object',
  properties: { name: { type: 'string' }, lean_definition: { type: 'string' }, intended_file: { type: 'string' }, prose: { type: 'string' } },
  required: ['name', 'lean_definition', 'intended_file', 'prose'],
}
const EXPANSION = {
  type: 'object',
  properties: {
    node: { type: 'string' },
    decision: { type: 'string', enum: ['decompose', 'leaf', 'base'] },
    reason: { type: 'string' },
    new_definitions: { type: 'array', items: DEF },
    children: { type: 'array', items: CHILD },
    proof_sketch: { type: 'string', description: 'glue using ONLY the children + standard glue (empty if leaf/base)' },
    signature_issues: { type: 'array', items: { type: 'string' }, description: 'problems found with the ON-DISK signature of this node (false / vacuous / missing hypothesis), with witness' },
    math_choices: { type: 'array', items: { type: 'string' } },
    glue_elaborated: { type: 'boolean', description: 'true if the parent glue was test-elaborated against the child signatures (children sorry)' },
    notes: { type: 'string' },
  },
  required: ['node', 'decision', 'reason', 'new_definitions', 'children', 'proof_sketch', 'signature_issues', 'math_choices', 'glue_elaborated', 'notes'],
}

async function mapLimit(items, limit, fn) {
  const results = new Array(items.length)
  let next = 0
  async function worker() {
    while (next < items.length) {
      const idx = next++
      try { results[idx] = await fn(items[idx], idx) } catch (e) { results[idx] = { node: items[idx].id, error: String(e) } }
    }
  }
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, () => worker()))
  return results
}

const results = await mapLimit(NODES, 3, (n) => agent(
`${CONTEXT}

NODE TO EXPAND: ${n.id} (find it in BLUEPRINT.md; read its on-disk declaration via the decl pointer).
Orchestrator notes for this node: ${n.hint}

Task (Stage C expansion): either (a) cite the node as an infra/mathlib base leaf (precise, verified citation), or (b) mark it a genuine-math leaf (its proof is real content), or (c) decompose it into 2–10 children (id, Lean signature, prose, status, citation if base; existing tree nodes may be reused as children with status "existing") AND write a one-paragraph proof sketch of THIS node using ONLY its children + basic glue. A needed non-trivial unstated lemma must be ADDED as a child, never relied on silently. New definitions go to HarmonicMap/Defs/. Test-elaborate all new child signatures and, if you decompose, the parent glue against the children (children with sorry bodies) in ONE scratch file; report elaborated/glue_elaborated honestly. If the ON-DISK signature of this node is false, vacuous or missing a hypothesis, report it in signature_issues with a witness (do not silently work around it).

${CONTRACT}`,
  { label: `expand:${n.id}`, phase: 'Expand', agentType: 'lean-worker', schema: EXPANSION }))

return results
