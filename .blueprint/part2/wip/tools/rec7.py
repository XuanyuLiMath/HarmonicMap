import os
C=os.environ['CC']
PLANREP=[('''### II.B.4 — ''','''### II.B.4 — ''')]
import re
_p='D:/27621/lean/HarmonicMap/PART2_PLAN.md'; _s=open(_p,encoding='utf-8').read(); _m=re.search(r'^### II\.B\.4 — .*\n',_s,flags=re.M).group(0)
PLANREP=[(_m,_m+f'''
**Proved** (commit `{C}`, statement unchanged, no open input): `Analysis/LadderNorms`, `Sphere/ParametricIntegral`, `SixSphere/{{SpectralGapParity, AngularGapRegularized, AngularGap, CouplingScalar, CouplingResidual, CouplingSums,
CouplingAlpha, CouplingGeom, CouplingMass, AngularEnergy}}`; 1,550 lines.
''')]
FILL=f'''**II.B.4, `angular_energy_estimates`** (commit `{C}`). The statement is unchanged; axioms `propext`, `Classical.choice`, `Quot.sound` only. The harmonic-map equation `hharm` and the frame `hF` are not used by the proof
(linter switched off for this theorem). Departures from main.tex: (a) in (E.AP) the length `φ = |V|` is replaced by `√(φ² + δ²)`, whose squared gradient is at most that of `φ` (closed formula, also at the zeros of `φ`), and
`δ → 0` is only the continuity of integrals with a parameter; (b) in (E.D1) the pairing `∫ (V · p) ⟨ξ, b⟩` is written as a sum over the target coordinates before the ladder norms `7/33` and `32/143` are used; the degrees `≥ 5` are
treated with the bound `|⟨ξ, b⟩| ≤ 1`, as in the paper.'''
POINTER='''Branch `n7-high`. Goal: all of Part II (`pr:high`), chapter by chapter, without stopping. Finished with the axioms `propext`, `Classical.choice`, `Quot.sound` only: II.A.1, II.A.2, II.A.3,
II.B.1, II.B.4, II.B.5, II.C.2, II.1, II.2, II.7, the converse `radial_isometry_satisfies_hypotheses` and the glue `main_n7_high`. II.3, II.4 and II.5 are proved from the statements of II.B.2, II.B.3 and II.C.1. 5 `sorry`s remain,
all chapter lemmas in `HarmonicMap/SixSphere/`: II.B.2, II.B.3 (only (E.PE) is open; the assembly is `ExteriorProducts` in `.blueprint/part2/wip/`), II.C.1 (only the reverse Hölder inequality `lengthChi_le` is open), II.6, II.D. The
proof of II.D is complete in `.blueprint/part2/wip/` (`LastTests`) up to `third_harmonic_core` and the coupling lemmas of II.B.2. The detailed plans are in `.blueprint/part2/`; finished modules that are not yet installed are in
`.blueprint/part2/wip/` (module prefix `P2`, to be replaced by the final path given in the plan; delete the folder when everything is installed).'''
