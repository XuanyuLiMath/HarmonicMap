export const meta = {
  name: 'blueprint-stage-c-wave3a',
  description: 'Stage C wave 3a: expand the two sums of the eq:all identity (one lean-worker each)',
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


const SHARED = `SHARED NODES ON DISK (reuse by node id with status "existing"; do NOT redeclare): isprobability-spheremeasure, integrable-sphere-of-continuouson (Sphere/Measure.lean), continuous-sphere-restrict (Calculus/HomExt.lean), contdiffon-homext-of-contdiffon, sphere-integral-normsq-one (∫‖u‖² = 1 for a smooth link), sphere-green-identity (Sphere/Green.lean: ∫ gradInner (homExt f) (homExt g) = −∫⟪Δ(homExt f), g⟫ for f, g with smooth homExt), gradnormsq-add (Calculus/GradInner.lean), continuouson-gradinner (Calculus/Continuity.lean), linktestfield-islinkvariation. Definitions: linkTestField (Defs/LinkTestField.lean): W_b ξ = (b − ⟪u ξ, b⟫ • u ξ) − (⟪ū, u ξ⟫ • b − ⟪b, u ξ⟫ • ū), i.e. W_b = P b − K_b ∘ u with the CONSTANT linear map K_b x = ⟪ū, x⟫ • b − ⟪b, x⟫ • ū; shiftedJacobiForm h u W = ∫ (gradNormSq (homExt W) + (h − gradNormSq (homExt u)) ‖W‖²) dσ (Defs/Link.lean); IsSmoothLink d k u (contDiffOn of homExt u off 0, mapsTo_sphere). The target is EuclideanSpace ℝ (Fin (k+1)) (dimension k+1); u is unit-valued on S^d, and homExt u is unit-valued on {0}ᶜ. Keep every new lemma GENERAL (any d, k; general inner product spaces where natural) — they are reused for d = 4.`

const NODES = [
  { id: 'shiftedjacobiform-zero-sum-orthonormalbasis', hint: `On disk: HarmonicMap/Link/EqAll.lean:HarmonicMap.shiftedJacobiForm_zero_sum_orthonormalBasis: ∑_α Q(W_{b_α}) = −(k−2) E. Orchestrator's hand-checked route (main.tex l.380–385):
(a) Jacobi invariance: for a CONSTANT continuous linear map K : F →L[ℝ] F and a smooth harmonic link u, Q(V − K∘u) = Q(V) for every smooth V. Reason: −Δ(K ∘ homExt u) = K(−Δ homExt u) = |∇u|² K u on S^d (Mathlib ContDiffAt.laplacian_CLM_comp_left + the harmonic equation hharm), so by sphere-green-identity the polarized form B(V, Ku) = ∫⟨∇V, ∇(Ku)⟩ − |∇u|²⟪V, Ku⟫ vanishes for every smooth V (including V = Ku); then expand Q(V − Ku) = Q(V) − 2B(V, Ku) + Q(Ku) (gradnormsq-add / a polarized Jacobi form). Decide whether to add a polarized Jacobi form def in HarmonicMap/Defs/ (jacobiBilin h u V W) or to state the invariance directly; state it GENERALLY.
(b) Rellich: for y = ⟪b, u⟫ (scalar), ∫|∇y|² = ∫|∇u|² y² (Green with f = g = y; Δ(homExt y) = ⟪b, Δ homExt u⟫ = −|∇u|² y on S^d).
(c) Pointwise for unit b: |∇(Pb)|² = |∇y|² + y²|∇u|² and ‖Pb‖² = 1 − y² (because ⟪homExt u, ∂ᵢ homExt u⟫ = 0 from ‖homExt u‖ = 1 on {0}ᶜ); hence Q(Pb) = 3∫|∇u|² y² − E.
(d) ONB sum: ∑_α ⟪b_α, u⟫² = ‖u‖² = 1 (OrthonormalBasis.sum_sq_norm_inner_*), so ∑_α Q(Pb_α) = 3E − (k+1)E = −(k−2)E.
Glue: Q(W_α) = Q(Pb_α − K_{b_α} u) = Q(Pb_α) by (a); sum with (c), (d). Decompose into clean children; make THIS node's glue pure composition. ${SHARED}` },
  { id: 'sum-integral-normsq-linktestfield-orthonormalbasis', hint: `On disk: HarmonicMap/Link/EqAll.lean:HarmonicMap.sum_integral_normSq_linkTestField_orthonormalBasis: ∑_α ∫‖W_α‖² = k(1−B) − (k−1)(B − S), B = ‖ū‖², S = ∫⟪ū,u⟫². No harmonicity. Route: (1) a POINTWISE algebraic identity, stated generally for a finite-dimensional inner product space F with an orthonormal basis b (index set of card k+1, i.e. finrank F = k+1), a unit vector y and any vector m: ∑_α ‖(b_α − ⟪y, b_α⟫ • y) − (⟪m, y⟫ • b_α − ⟪b_α, y⟫ • m)‖² = k − 2k⟪m,y⟫ + ‖m‖² + (k−1)⟪m,y⟫² (Parseval ∑⟪b_α,x⟫⟪b_α,z⟫ = ⟪x,z⟫, ∑‖b_α‖² = k+1); (2) integrate over σ: ∫1 = 1 (isprobability-spheremeasure), ∫⟪ū, u⟫ = ⟪ū, ∫u⟫ = ‖ū‖² (integral_inner, def sphereAverage), ∫⟪ū,u⟫² = S; integrability of continuous functions on the sphere; (3) ring: k − 2kB + B + (k−1)S = k(1−B) − (k−1)(B−S). Decide leaf vs. decomposition for the pointwise identity (it is finite-dimensional linear algebra). ${SHARED}` },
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

const results = await mapLimit(NODES, 2, (n) => agent(
`${CONTEXT}

NODE TO EXPAND: ${n.id} (find it in BLUEPRINT.md; read its on-disk declaration via the decl pointer).
Orchestrator notes for this node: ${n.hint}

Task (Stage C expansion): either (a) cite the node as an infra/mathlib base leaf (precise, verified citation), or (b) mark it a genuine-math leaf (its proof is real content), or (c) decompose it into 2–10 children (id, Lean signature, prose, status, citation if base; existing tree nodes may be reused as children with status "existing") AND write a one-paragraph proof sketch of THIS node using ONLY its children + basic glue. A needed non-trivial unstated lemma must be ADDED as a child, never relied on silently. New definitions go to HarmonicMap/Defs/. Test-elaborate all new child signatures and, if you decompose, the parent glue against the children (children with sorry bodies) in ONE scratch file; report elaborated/glue_elaborated honestly. If the ON-DISK signature of this node is false, vacuous or missing a hypothesis, report it in signature_issues with a witness (do not silently work around it).

${CONTRACT}`,
  { label: `expand:${n.id}`, phase: 'Expand', agentType: 'lean-worker', schema: EXPANSION }))

return results
