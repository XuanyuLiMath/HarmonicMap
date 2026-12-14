export const meta = {
  name: 'blueprint-stage-c-wave3b',
  description: 'Stage C wave 3b: expand the Parseval identities and the low-degree component lemmas (one lean-worker each)',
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
Relevant on-disk files: HarmonicMap/Defs/{Calculus,Sphere,TangentMap,Link,RadialTest,GradInner,RoundHarmonics}.lean (definitions — frozen ones: Calculus, Sphere, TangentMap, Link), HarmonicMap/Port/Polar.lean (PROVEN port: HarmonicMap.integral_polar, integral_polar_prod, integrable_polar_prod, integral_ioiPow, integrable_ioiPow_iff, ...), HarmonicMap/Defs/LinkTestField.lean, HarmonicMap/Defs/Harmonics.lean, HarmonicMap/Sphere/Parseval.lean, HarmonicMap/Calculus/{HomExt,Harmonic,GradInner,Continuity}.lean, HarmonicMap/LinearAlgebra/Isometry.lean, HarmonicMap/Analysis/RadialHardy.lean, HarmonicMap/Sphere/{Measure,Moments,Polar,Green,RoundHarmonics,SpectralGap,Defect}.lean, HarmonicMap/Link/{RadialTest,Separation,JacobiForm,EqAll,Defect,AffineEnergy,Rigidity}.lean, HarmonicMap/Statement.lean (frozen).
Paper: main.tex (source of truth). REUSE.md: reuse survey; local clones of external repos: ${SCRATCH}\\ext_survey\\clones\\dg (qinz1yang/differential-geometry @260d78bd, SAME pin — HilbertSchmidt, Laplacian product/chain rules, Radial.lean fderiv_normalize_apply), ${SCRATCH}\\ext_survey\\clones\\roos-j__lean-spherical (toSphere O(d)-invariance), ${SCRATCH}\\ext_survey\\clones\\na0b__pharmonicpoly-lean (MvPolyLaplacian, GradientEuler), TauCeti files ${SCRATCH}\\pr_survey\\ext\\tcfiles\\ (radial Hardy + sharpness; harmonic polynomials, Fischer decomposition; sphere restriction + L2 completeness; polar coordinates). Mathlib PR #43604 (laplacian_comp_smul, not merged at pin).
To test-elaborate: write a scratch .lean in ${SCRATCH}\\stageC\\<your node id>\\ importing the needed project modules (e.g. \`import HarmonicMap.Sphere.Defect\`) plus narrow Mathlib modules and run \`lake env lean <file>\` FROM THE PROJECT ROOT. NEVER \`import Mathlib\` (6 min). The machine has 16 GB RAM and other agents compile concurrently: compile sparingly (batch your signatures into one scratch file). NEVER write into the project tree.
PINNED CONVENTIONS (BLUEPRINT.md header): Mathlib Δ (non-positive); gradNormSq = Σ‖Df eᵢ‖² (stdOrthonormalBasis); extrinsic sphere calculus via homExt; ∞ = C^∞ (open scoped ContDiff), never ω; normalized sphereMeasure for sphere integrals, raw volume.toSphere/volumeIoiPow for polar coordinates; F-valued Bochner integrals need a complete target, use [FiniteDimensional ℝ F] when integrating F-valued maps.
USER DIRECTIVE: check REUSE.md and search again before any infrastructure child; children dischargeable by existing or ported code must cite the source (repo@commit:file:decl, "port"); spherical-harmonic and polar-coordinate infrastructure must be GENERAL-d (general target where natural), reusable for d = 4, 5, 6.
REUSE EXISTING NODES: if an existing on-disk declaration of the tree (any decl in BLUEPRINT.md) is what you need, list it as a child by its node id with status "existing" — do not redeclare it.`


const SHARED = `SPHERICAL-HARMONIC API ON DISK (read HarmonicMap/Defs/Harmonics.lean and HarmonicMap/Sphere/Parseval.lean first): sphericalEigenvalue d j = j(j+d−1); sphericalHarmonic d j : Submodule ℝ (Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d+1))))) = span of a.e.-classes of restrictions of harmonic (∑ᵢ ∂ᵢ∂ᵢP = 0) homogeneous degree-j MvPolynomials; instance sphericalHarmonic.instFiniteDimensional (leaf); harmonicComponentSq d j g = ‖orthogonalProjectionOnto (sphericalHarmonic d j) (toLp of g restricted)‖² (0 if not MemLp). Other on-disk nodes you may reuse as "existing": sphere-green-identity (Sphere/Green.lean, extrinsic Green ∫ gradInner (homExt f)(homExt g) = −∫⟪Δ(homExt f), g⟫), laplacian-homext-linear (j = 1 eigenvalue), sphere-inner-mean-zero, sphere-inner-moment, isprobability-spheremeasure, continuous-sphere-restrict, integrable-sphere-of-continuouson, homExt scaling lemmas in Calculus/HomExt.lean, continuouson-laplacian-contdiffon, gradnormsq-homext-component-sum. The four nodes of this wave are siblings expanded IN PARALLEL: if two of them need the same helper (e.g. "sphericalHarmonic d 0 = constants", "sphericalHarmonic d 1 = linear forms", "orthogonality of distinct degrees", "MemLp of a continuous restriction", "the eigenvalue bridge Δ(homExt P) = −λ_j P on S^d"), give it the SAME id and Lean name as suggested here so the orchestrator can dedup: sphericalharmonic-zero-eq-span-one (HarmonicMap.sphericalHarmonic_zero_eq), sphericalharmonic-one-eq-linear (HarmonicMap.sphericalHarmonic_one_eq), sphericalharmonic-orthogonal (HarmonicMap.sphericalHarmonic_orthogonalFamily), memlp-sphere-of-continuouson (HarmonicMap.memLp_sphere_of_continuousOn_homExt), laplacian-homext-harmonic-poly (HarmonicMap.laplacian_homExt_harmonicPoly), sphericalharmonic-dense (HarmonicMap.sphericalHarmonic_iSup_dense). Keep everything general d (d = 0 included: S⁰ = {±1}; note λ₀ = λ₁ = 0 when d = 0, so degree-0/degree-1 orthogonality cannot come from distinct eigenvalues there — use ∫⟪ξ,a⟫ = 0 instead).`

const NODES = [
  { id: 'sphere-l2-parseval', hint: `On disk: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphere_l2_parseval: HasSum (j ↦ ‖Π_j g‖²) (∫ g²) for g with homExt g smooth off 0. Ingredients: (i) orthogonality of distinct degrees (eigenvalue bridge Δ(homExt P)(ξ) = −λ_j P(ξ) for harmonic homogeneous P of degree j [Δ(r^{−j}P) = −j(j+d−1) r^{−j−2} P by Euler x·∇P = jP] + the symmetric extrinsic Green identity: λ_i⟨Y_i,Y_j⟩ = λ_j⟨Y_i,Y_j⟩; λ_i = λ_j with i ≠ j only for d = 0, {i,j} = {0,1}, handled by ∫⟪ξ,a⟫ = 0) ⇒ OrthogonalFamily; (ii) completeness: ⨆_j sphericalHarmonic d j is dense in L² — DECIDE: port TauCeti (TauCetiProject/TauCeti@0cbc0c7478bfe63a61e0380dde483d6e9017c1c2: Analysis/MvPolynomial/Sphere.lean:511 eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero, local snapshot in the scratch tcfiles dir; enumerate its transitive dependency closure and API drift vs our pin) OR rebuild on the pinned Mathlib: Stone–Weierstrass for polynomial restrictions on the compact sphere (grep Mathlib ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints, polynomialFunctions), density of continuous functions in L² for a finite Borel measure on a compact space (grep ContinuousMap.toLp_denseRange / Lp.boundedContinuousFunction_dense), and the harmonic decomposition of a polynomial's restriction (P = H + |x|²Q, main.tex l.330–333 formula Δ(|x|^{2a}P_j) = 2a(2j+2a+d−1)|x|^{2a−2}P_j); (iii) IsHilbertSum ⇒ ‖f‖² = ∑ ‖Π_j f‖² (Mathlib IsHilbertSum / OrthogonalFamily API, cf. Analysis/Fourier/AddCircle.lean) and ‖toLp g‖² = ∫ g². Report the port-vs-rebuild decision with cost estimates; prefer the smaller verified leaf set. ${SHARED}` },
  { id: 'sphere-dirichlet-parseval', hint: `On disk: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.sphere_dirichlet_parseval: HasSum (j ↦ λ_j ‖Π_j g‖²) (∫ |∇ homExt g|²). Suggested route: ∫|∇g|² = −∫ Δ(homExt g)·g (sphere-green-identity with f = g); h := −Δ(homExt g) restricted to S^d is smooth (Δ(homExt g) is degree −2 homogeneous: laplacian-homext-smul, so homExt of its restriction is r² Δ(homExt g), smooth off 0); self-adjointness: for Y ∈ sphericalHarmonic d j, ⟨h, Y⟩ = ⟨∇g, ∇Y⟩ = ⟨g, −ΔY⟩ = λ_j ⟨g, Y⟩ (Green twice + eigenvalue bridge), so Π_j h = λ_j Π_j g; polarized Parseval ⟨h, g⟩ = ∑_j ⟨Π_j h, Π_j g⟩ (from the same IsHilbertSum as sphere-l2-parseval) gives ∑ λ_j ‖Π_j g‖². Decompose so the glue is composition; reuse the shared helper ids. ${SHARED}` },
  { id: 'harmoniccomponentsq-zero-eq-zero', hint: `On disk: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.harmonicComponentSq_zero_eq_zero: ∫ g = 0 ⇒ ‖Π₀ g‖² = 0. Route: sphericalHarmonic d 0 = span{1} (homogeneous degree 0 ⇒ constant; constants are harmonic) — shared helper sphericalharmonic-zero-eq-span-one; projection onto span{1} vanishes iff ⟨toLp g, 1⟩ = ∫ g = 0 (Mathlib orthogonalProjectionOnto_eq_zero_iff / Submodule.mem_orthogonal_singleton_iff_inner_right, L2 inner = integral: MeasureTheory.L2.inner_def); MemLp from continuity (shared helper memlp-sphere-of-continuouson). ${SHARED}` },
  { id: 'harmoniccomponentsq-one-eq-zero', hint: `On disk: HarmonicMap/Sphere/Parseval.lean:HarmonicMap.harmonicComponentSq_one_eq_zero: (∀ a, ∫⟪ξ,a⟫ • g = 0) ⇒ ‖Π₁ g‖² = 0. Route: sphericalHarmonic d 1 = {toLp (ξ ↦ ⟪ξ,a⟫)} (homogeneous degree 1 = linear forms, automatically harmonic) — shared helper sphericalharmonic-one-eq-linear; projection vanishes iff toLp g ⊥ every linear form ⟺ h1 (L² inner = integral). ${SHARED}` },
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
