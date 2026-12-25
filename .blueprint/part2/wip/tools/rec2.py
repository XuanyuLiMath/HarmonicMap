PLAN={'Headline items':'''- `main_n7_high`: glue proved (commit `ae89883`); it depends only on `link_classification_d6_high`.
- `radial_isometry_satisfies_hypotheses`: proved, standard axioms only (`Model/RadialIsometry.lean`, 300 lines).'''}
FILL='''**Converse, `radial_isometry_satisfies_hypotheses`** (`Model/RadialIsometry.lean`). The statement is unchanged. An admissible field is split as `Ψ = L X + Y` with `X = Lᵗ Ψ` and `Y`
perpendicular to the range of the isometric embedding `L`; the part `X` is the square case (`secondVariation_normalize_nonneg`), and `Y` is covered by the radial Hardy inequality, because
`25/4 - 6 ≥ 0`. Proved by a helper prover, installed after a check of the statement and of the axioms.

**Review of II.2 and II.7** (independent agent): no mathematical finding; statements unchanged, axioms standard. It found wrong line numbers of main.tex in 17 docstrings, which are corrected.'''
POINTER='''Branch `n7-high`. Goal: all of Part II (`pr:high`), chapter by chapter, without stopping. Finished with the axioms `propext`, `Classical.choice`, `Quot.sound` only: II.A.1, II.A.2, II.A.3,
II.1, II.2, II.7, the converse `radial_isometry_satisfies_hypotheses` and the glue `main_n7_high`. 12 `sorry`s remain, all chapter lemmas in `HarmonicMap/SixSphere/`: II.B.1–II.B.5, two in II.C,
II.3, II.4, II.5, II.6, II.D. All of them are in progress. The detailed plans (targets, lemmas with statements, numerical checks) are in `.blueprint/part2/`; finished modules that are not yet
installed are in `.blueprint/part2/wip/` (module prefix `P2`, to be replaced by the final path given in the plan; delete the folder when everything is installed).'''
