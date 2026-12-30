# HarmonicMap — project conventions (binding; outranks generic protocol files)

Source of truth for the mathematics: `main.tex` in the project root
(X. Li, "Classification of sphere-valued stable tangent maps in critical dimensions").
Cite it by label (`th:main`, `pr:link`, `pr:low`, `pr:five`, `pr:high`, `pr:self`,
`lem:model`, `lem:pairs`, `eq:link`, `eq:defect`, ...) and by chapter (I.1, II.3, 4B, ...).

## Scope

- The formal target is the SMOOTH version of `th:main`: U : R^n \ {0} -> S^k smooth,
  U(λx) = U(x) for all λ > 0 and x ≠ 0, harmonic (ΔU + |∇U|^2 U = 0 on R^n \ {0}),
  nonconstant, and stable in the sense Q_U(Ψ) = ∫ (|∇Ψ|^2 - |∇U|^2 |Ψ|^2) >= 0 for every
  smooth Ψ : R^n -> R^{k+1} with compact support in R^n \ {0} and U·Ψ = 0.
  Conclusion: ∃ A, Aᵀ A = I_n ∧ ∀ x ≠ 0, U x = A (x/|x|).
- Proof route: the SMOOTH half of `pr:link` (main.tex lines ~258–271: polar formula for the
  link equation, and the radial Hardy / separation-of-variables argument with
  Ψ(rξ) = η(r) W(ξ)) gives the link u : S^d -> S^k with H(W) >= 0; then the link-level
  propositions `pr:low`, `pr:five`, `pr:high`, `pr:self` finish.
- W^{1,2}_loc maps, stationarity, and the regularity input [LiRegularity, Thm 1.1] are
  OUT OF SCOPE. Do not build Sobolev / geometric-measure-theory infrastructure.
  The converse direction of `th:main` is optional and comes last.
- Work in this order, one headline at a time: d=3 (`pr:low`, k=3), d=4 (`pr:low`, k=4),
  d=5 (`pr:five`), d=6 k>=7 (`pr:high`), d=6 k=6 (`pr:self`).

## Mathematical conventions (from main.tex; do not change without asking)

- S^k ⊂ R^{k+1} is the unit sphere; link dimension d = n - 1; h = (d-1)^2/4.
- Integrals over S^d use the NORMALIZED measure (total mass 1).
- Δ = div ∇ (non-positive Laplacian). Harmonic: Δu + |∇u|^2 u = 0.
- Calculus on S^d is EXTRINSIC: a function/field on S^d is identified with its
  degree-0 homogeneous extension to R^{d+1} \ {0}; dW is the ambient differential.
- H(W) = ∫ (|dW|^2 + (h - |∇u|^2)|W|^2) for smooth W : S^d -> R^{k+1} with W·u = 0.
  The link-level lemmas use the hypothesis H(W) >= 0 for all such W
  (equivalently λ_1(J_u) >= -h; state it with H(W) >= 0, not with eigenvalues).
- Conclusion form: ∃ A, Aᵀ A = I_{d+1} ∧ ∀ ξ ∈ S^d, u ξ = A ξ
  (A ∈ O(d+1) when k = d).

## Reusing existing Lean code (search BEFORE building new infrastructure)

Before defining anything new or proving any general lemma, search in this order:
1. Mathlib at the pinned version (local `.lake/packages/mathlib`, grep), then Loogle /
   LeanSearch / Moogle for statement-shaped queries.
2. Open Mathlib PRs and the Lean Zulip (#mathlib4, #Is there code for X?).
3. External Lean 4 projects on GitHub / arXiv code links, e.g. (starting points, verify each):
   - `qinz1yang/differential-geometry` (Riemannian geometry, Laplacian on manifolds; the
     origin of the /prove protocol files in ~/.claude);
   - the De Giorgi–Nash–Moser formalization (weak derivatives, Sobolev on balls) and
     `alejandro-soto-franco/EllipticPDE` (linear elliptic PDE);
   - the Carleson and sphere-packing projects (harmonic analysis, Fourier/Parseval style API);
   - any project with spherical harmonics, Legendre/Gegenbauer polynomials, polar coordinates
     on R^n, Bochner formula, or harmonic maps.
For every candidate record in REUSE.md: URL + commit, license, Lean/Mathlib version,
which declarations are reusable, and the porting cost. Rules:
- Prefer COPYING small, self-contained declarations (with attribution comment: source URL,
  commit, license) over adding a Lake dependency. Add a dependency only if it builds against
  our pinned Mathlib; never change our Mathlib/Lean version for it without asking me.
- Copied code must pass the same gates: no `sorry`, no `native_decide`, no extra axioms.
- Do not copy code whose license forbids it or is missing; record it in REUSE.md and ask me.

## Lean conventions

- Prefer existing Mathlib API (`EuclideanSpace`, `Metric.sphere`, `Measure.toSphere`,
  `ContDiff`, `fderiv`, `Matrix.orthogonalGroup`, `LinearIsometry`) over new definitions.
- New definitions live in `HarmonicMap/Defs/`; headline statements in `HarmonicMap/Statement.lean`.
  Once I approve `Statement.lean`, its definitions and theorem statements are FROZEN.
  Frozen on 2026-12-22 (commit `877c543`): `link_classification_d6_high`, `main_n7_high`,
  `radial_isometry_satisfies_hypotheses` and the definitions in `HarmonicMap/Defs/SixSphere*.lean`.
  The chapter lemmas in `HarmonicMap/SixSphere/` are intermediate and are not frozen.
  Check with `sh .blueprint/sigSweep.sh 877c543` (no frozen name CHANGED or REMOVED) and
  `git diff 877c543 -- 'HarmonicMap/Defs/SixSphere*.lean'` (empty): the sweep reads only the text before
  `:=`, so it does not see a change in the body of a `def`.
  Frozen on 2026-12-30 (commit `12d0489`): `link_classification_d6_self`, `main_n7_self`, `main_n7`
  (`HarmonicMap/Statement.lean`) and `th_main_smooth` (`HarmonicMap/MainTheorem.lean`). The definitions they
  use are in `HarmonicMap/Defs/` (`Calculus`, `Link`, `Sphere`, `TangentMap`) and were already frozen.
  The definitions in `HarmonicMap/Defs/Self*.lean` and `IsStableTangentMap.congr` are intermediate and are
  not frozen. Check with `python .blueprint/sig_sweep.py 12d0489` (no frozen name CHANGED or REMOVED); it
  also compares the bodies of definitions.
- Finite rational checks (main.tex I.5, 3D, 8 and the Python block at the end of main.tex)
  must be kernel-checked (`norm_num`, `decide`, certificates). `native_decide` is FORBIDDEN:
  it adds the axiom `Lean.ofReduceBool` and breaks the axiom gate
  `[propext, Classical.choice, Quot.sound]`.
- Ask me before any change to a mathematical convention or to a frozen statement.
