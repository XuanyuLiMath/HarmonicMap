-- Reachability from compiled proof terms: transitive closure of constants used by each headline, main_n4 and main_n5.
-- Run with `lake env lean .blueprint/reachFromHeadline.lean` after a full build (needs `import all` + allowOpaque).
module

-- skipped non-module HarmonicMap.Basic
import all HarmonicMap.Defs.Calculus
import all HarmonicMap.Defs.Sphere
import all HarmonicMap.Defs.TangentMap
import all HarmonicMap.Defs.Link
import all HarmonicMap.Defs.RadialTest
import all HarmonicMap.Defs.GradInner
import all HarmonicMap.Defs.RoundHarmonics
import all HarmonicMap.Defs.LinkTestField
import all HarmonicMap.Defs.Harmonics
import all HarmonicMap.Defs.ConformalField
import all HarmonicMap.Defs.JacobiBilin
-- skipped non-module HarmonicMap.Port.Polar
-- skipped non-module HarmonicMap.Port.RadialHardySharp
import all HarmonicMap.Calculus.HomExt
import all HarmonicMap.Calculus.Harmonic
import all HarmonicMap.Calculus.GradInner
import all HarmonicMap.Calculus.Continuity
import all HarmonicMap.Calculus.Laplacian
import all HarmonicMap.Calculus.ConformalField
import all HarmonicMap.LinearAlgebra.Isometry
import all HarmonicMap.Analysis.RadialHardy
import all HarmonicMap.Analysis.L2Parseval
import all HarmonicMap.Sphere.Measure
import all HarmonicMap.Sphere.Moments
import all HarmonicMap.Sphere.Polar
import all HarmonicMap.Sphere.Parseval
import all HarmonicMap.Sphere.Green
import all HarmonicMap.Sphere.RoundHarmonics
import all HarmonicMap.Sphere.SpectralGap
import all HarmonicMap.Sphere.Defect
import all HarmonicMap.Sphere.FirstMoment
import all HarmonicMap.Link.RadialTest
import all HarmonicMap.Link.Separation
import all HarmonicMap.Link.JacobiForm
import all HarmonicMap.Link.EqAll
import all HarmonicMap.Link.Defect
import all HarmonicMap.Link.AffineEnergy
import all HarmonicMap.Link.Rigidity
import all HarmonicMap.Link.JacobiBilin
import all HarmonicMap.Link.Conformal
import all HarmonicMap.Link.Stress
import all HarmonicMap.Link.LowFour
import all HarmonicMap.Statement

open Lean Elab Command
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`HarmonicMap.main_n4]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
      for c in deps do
        if (`HarmonicMap).isPrefixOf c && !seen.contains c then
          todo := todo.push c
  let names := seen.toList.map toString |>.toArray.qsort (· < ·)
  for s in names do
    logInfo m!"REACHED HarmonicMap.main_n4 {s}"

#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`HarmonicMap.main_n5]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
      for c in deps do
        if (`HarmonicMap).isPrefixOf c && !seen.contains c then
          todo := todo.push c
  let names := seen.toList.map toString |>.toArray.qsort (· < ·)
  for s in names do
    logInfo m!"REACHED HarmonicMap.main_n5 {s}"
