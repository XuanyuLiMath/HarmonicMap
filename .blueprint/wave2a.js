export const meta = {
  name: 'blueprint-stage-c-wave2a',
  description: 'Stage C wave 2a: expand the spectral-gap engine and the eq:all identity (one lean-worker each)',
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


const NODES = [
  { id: 'spectral-gap-scalar', hint: `THE spherical-harmonic engine, scalar case (on disk: HarmonicMap/Sphere/SpectralGap.lean:HarmonicMap.spectral_gap_scalar; the F-valued spectral_gap is already reduced to it). main.tex l.324–339 route: λ_j = j(j+d−1) from the polar formula Δ(|x|^{2a}P_j) = 2a(2j+2a+d−1)|x|^{2a−2}P_j applied to homogeneous harmonic P_j; induction decomposes the restriction of any polynomial into spherical harmonics; polynomials are uniformly dense on the sphere (Stone–Weierstrass); different degrees are orthogonal; Parseval (also applied to (−Δ)^m u) justifies expansions for smooth functions.
Concrete extrinsic facts already available on disk: sphere-green-identity (HarmonicMap.sphere_green_identity), laplacian-homext-linear (j = 1 eigenvalue), homExt scaling lemmas in Calculus/HomExt.lean. Note the direct eigenvalue computation: for P homogeneous of degree j and harmonic on ℝ^{d+1}, homExt P = ‖x‖^{−j} P, and Δ(r^{−j}P) = [(−j)(−j+d−1) + 2(−j)j] r^{−j−2}P = −j(j+d−1) r^{−j−2} P (Euler x·∇P = jP), so Δ(homExt P)(ξ) = −j(j+d−1) P(ξ) on S^d — no polar Laplacian needed.
DESIGN DECISION you must make and justify (report it in notes; flag "MATH CHOICE" only if the two routes give different STATEMENTS): (A) port TauCeti (files in the scratch tcfiles dir: Analysis/MvPolynomial/Sphere.lean harmonicSphereRestriction + eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero (L² completeness, measure-agnostic?) + topologicalClosure_iSup_map_toLp_harmonicSphereRestriction; RingTheory/MvPolynomial/Harmonic.lean fischerEquiv; Analysis/MvPolynomial/Laplacian.lean) — TauCeti pins a NEWER Mathlib, so enumerate the transitive TauCeti dependency closure of what you would port and estimate API drift; versus (B) build the paper's route on the pinned Mathlib: Mathlib multivariate Stone–Weierstrass (grep ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints / polynomial functions on a compact set), MvPolynomial + the paper's |x|^{2a}P_j formula for the harmonic decomposition, Mathlib IsHilbertSum / OrthogonalFamily / Lp for Parseval. Prefer the route with the smaller, better-verified leaf set; port leaves must cite repo@commit:file:decl. Whatever you choose: introduce the needed GENERAL-d definitions for HarmonicMap/Defs/ (e.g. the degree-j spherical-harmonic subspace of L²(sphereMeasure) or of smooth functions) and decompose so that each child is either a port-leaf, a precise genuine-math leaf, or a pending node with a clear statement. This API (Π_j, λ_j, Parseval) will be reused for d = 4, 5, 6 (pr:low d = 4 needs Π_2 explicitly), so state the Parseval/eigenvalue lemmas for all j, not only the gap. Make THIS node's glue pure composition (gap from Parseval + λ_j ≥ 2(d+1) for j ≥ 2 + Π₀g = Π₁g = 0 from h0, h1).` },
  { id: 'eq-all-sum-identity', hint: `On disk: HarmonicMap/Link/EqAll.lean:HarmonicMap.shiftedJacobiForm_sum_orthonormalBasis — eq:all for ANY shift h (the orchestrator generalized hShift d → h; check this is still correct). W_b = linkTestField u b (HarmonicMap/Defs/LinkTestField.lean) = P b − K_b u pointwise. Orchestrator's hand-checked route (main.tex l.380–388):
(1) H_h(W) = Q(W) + h∫‖W‖² — existing node shifted-jacobi-hshift (HarmonicMap.shiftedJacobiForm_hShift_eq).
(2) For ANY constant continuous linear map K (here K_b = b ūᵀ − ū bᵀ), harmonicity on the sphere gives Δ(K∘homExt u) = K Δ(homExt u) = −|∇u|² K u on S^d (Mathlib ContDiffAt.laplacian_CLM_comp_left), so by Green (existing node sphere-green-identity) the polarized Jacobi form vanishes: Q(K u, V) = 0 for every smooth V; hence Q(V − K u) = Q(V). State a GENERAL lemma (any d, any target, any constant K), e.g. shiftedJacobiForm 0 u (fun ξ => V ξ − K (u ξ)) = shiftedJacobiForm 0 u V for smooth harmonic u and smooth V; it needs a polarization of Q (a polarized Jacobi form def in HarmonicMap/Defs/, or an expansion via gradNormSq_add / gradInner).
(3) Rellich: for y = ⟪b, u⟫, ∫|∇y|² = ∫|∇u|² y² (Green + Δy = ⟪b, Δu⟫ = −|∇u|² y).
(4) Pointwise for unit b: |∇(Pb)|² = |∇y|² + y²|∇u|² (cross term ⟪u, ∂ᵢu⟫ = 0 because homExt u is unit-valued on {0}ᶜ), ‖Pb‖² = 1 − y²; with (3): Q(Pb) = 3∫|∇u|² y² − E.
(5) ONB sums: ∑_α ⟪b_α, u⟫² = ‖u‖² = 1 ⇒ ∑_α Q(Pb_α) = 3E − (k+1)E = −(k−2)E; ∑_α ∫‖W_α‖² = k(1−B) − (k−1)(B − S) from pointwise ∑‖Pb_α‖² = k, ∑⟪Pb_α, K_α u⟫ = k⟪ū,u⟫, ∑‖K_{b_α}u‖² = B + (k−1)⟪ū,u⟫² (needs ‖u‖ = 1, isprobability-spheremeasure, sphere-integral-normsq-one).
Decompose into clean general-(d,k) children (reused for d = 4); make this node's glue pure composition. Integrability of continuous functions on the sphere: if you need it, use ONE shared child named integrable-sphere-of-continuouson (HarmonicMap.integrable_sphere_of_continuousOn_homExt in HarmonicMap/Sphere/Measure.lean: (d) (g : EuclideanSpace ℝ (Fin (d+1)) → F) (hg : ContinuousOn (homExt g) {0}ᶜ) : Integrable (fun ξ : sphere 0 1 => g ξ) (sphereMeasure _)) — the orchestrator will declare it; list it with status "pending-shared".` },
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
