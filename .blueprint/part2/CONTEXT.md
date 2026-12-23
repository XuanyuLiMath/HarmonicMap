# Shared context for work on Part II (read first)

Repository: D:/27621/lean/HarmonicMap (branch n7-high). READ-ONLY for helper agents: never edit, create or delete files in it, never run `lake build`, never commit.
Paper: main.tex in the repository. Part II is lines 833-4178. Plan: PART2_PLAN.md (section 3 has one entry per chapter lemma). Conventions: CLAUDE.md.
Chapter lemmas (statements with sorry): HarmonicMap/SixSphere/{EightColumns,Comparison,FirstReduction,StressTest,SevenColumns,LastTests,Exclusion,DegreeCoupling,
ThirdHarmonic,ExteriorProducts,AngularEnergy,AngularInverse,LengthMoments}.lean.
FROZEN (must not change): HarmonicMap/Statement.lean and the definitions in HarmonicMap/Defs/SixSphere*.lean. Chapter lemmas may be adjusted only if the paper
supports it and the glue in Statement.lean (theorem link_classification_d6_high) still compiles.
Already proved and usable: everything else. Main tools:
- Link/{Residual,DegreeMass,Array,ArrayLinear,ArrayCurrent,JacobiBilin,JacobiForm,EqAll,SingleField,Stress,StressHessian,HomExtHessian,Conformal,Hessian}.lean,
  Sphere/{Parseval,SpectralGap,Defect,FirstMoment,Moments,QuadraticMoment,HarmonicPoly,RoundHarmonics,Green,Ladder,LadderPolar,SphereMul,CurrentOperator,Polar,EnergyProduct}.lean,
  Calculus/{HomExt,Laplacian,LinearHomExt,EvalPoly}.lean, Analysis/{IntegralCauchySchwarz,L2Parseval,HarmonicLadder}.lean,
  SixSphere/{ArrayTrace,Strain,Projection,MeanEnergy,ConformalMass,MatchedTest,SecondMatchedTest,MatchedScalars,InitialBounds}.lean, LinearAlgebra/*.lean.
- Conventions: S^d in R^{d+1}, functions extended by homExt (degree 0), conformalField u a = D(homExt u)(.) a, sphereMeasure is a probability measure,
  harmonicProj d j g is the degree-j component in L2, harmonicComponentSq its squared norm, sphericalEigenvalue d j = j (j + d - 1), h = hShift 6 = 25/4, x / 0 = 0.
Lean 4.36.0, Mathlib v4.36.0 (.lake/packages/mathlib). No native_decide, no new axioms, no sorry in a finished file, no set_option maxHeartbeats.
Python: ONLY  /c/Users/27621/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -I  with PYTHONDONTWRITEBYTECODE=1 (Git Bash). The command
`python` on PATH is a stub that does nothing (exit 49). There is no numpy; use fractions and plain floats; keep every script below one minute.
Scratch root: C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2
