-- Direct theorem-to-theorem edges of the compiled proofs, for every theorem of the project. Used by .blueprint/mkTree.sh.
-- Run with `lake env lean .blueprint/edges.lean` after a full build.
module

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
import all HarmonicMap.Port.Polar
import all HarmonicMap.Port.RadialHardySharp
import all HarmonicMap.Calculus.HomExt
import all HarmonicMap.Calculus.Harmonic
import all HarmonicMap.Calculus.GradInner
import all HarmonicMap.Calculus.Continuity
import all HarmonicMap.Calculus.Laplacian
import all HarmonicMap.Calculus.ConformalField
import all HarmonicMap.Calculus.RaySplit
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
import all HarmonicMap.Sphere.TangentField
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
import all HarmonicMap.Defs.LinkResidual
import all HarmonicMap.Defs.HarmonicLadder
import all HarmonicMap.Defs.FiveSphereData
import all HarmonicMap.Defs.FiveSphereBox
import all HarmonicMap.LinearAlgebra.SingularFrames
import all HarmonicMap.Analysis.HarmonicLadder
import all HarmonicMap.Sphere.Ladder
import all HarmonicMap.Sphere.QuadraticMoment
import all HarmonicMap.Link.SingleField
import all HarmonicMap.Link.Residual
import all HarmonicMap.Link.LinkMoment
import all HarmonicMap.Link.FiveGram
import all HarmonicMap.FiveSphere.Gram
import all HarmonicMap.FiveSphere.NearEquality
import all HarmonicMap.FiveSphere.RootSum
import all HarmonicMap.FiveSphere.Rounding
import all HarmonicMap.FiveSphere.BoxBounds
import all HarmonicMap.FiveSphere.BoxSound
import all HarmonicMap.FiveSphere.BoxCheck.Basic
import all HarmonicMap.FiveSphere.BoxCheck.Part1
import all HarmonicMap.FiveSphere.BoxCheck.Part2
import all HarmonicMap.FiveSphere.BoxCheck.Part3
import all HarmonicMap.FiveSphere.BoxCheck.Part4
import all HarmonicMap.FiveSphere.BoxCheck
import all HarmonicMap.FiveSphere.Exclusion
import all HarmonicMap.Link.FiveSphere
import all HarmonicMap.Model.RadialProjection
import all HarmonicMap.Statement

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let inProject (n : Name) : Bool := (`HarmonicMap).isPrefixOf n || n == `HarmonicMap
  let isThm (n : Name) : Bool := match env.find? n with
    | some (.thmInfo _) => inProject n && !n.isInternalDetail
    | _ => false
  let deps (n : Name) : Array Name := match env.find? n with
    | none => #[]
    | some ci => ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
  let mut out : Array String := #[]
  for (n, _) in env.constants.map₁.toList do
    if isThm n then
      let mut seen : NameSet := {}
      let mut todo : Array Name := deps n
      let mut direct := false
      let mut kids : Array Name := #[]
      while h : todo.size > 0 do
        let c := todo.back
        todo := todo.pop
        if seen.contains c then continue
        seen := seen.insert c
        if c == ``sorryAx then direct := true
        else if isThm c then kids := kids.push c
        else if inProject c && c.isInternalDetail then todo := todo ++ deps c
      let file := match env.getModuleIdxFor? n with
        | some i => (env.header.moduleNames[i.toNat]!).toString.replace "." "/" ++ ".lean"
        | none => "?"
      let doc := ((← findDocString? env n).getD "").replace "\n" " "
      out := out.push s!"NODE\t{n}\t{file}\t{if direct then "sorry" else "done"}\t{doc}"
      for k in kids do out := out.push s!"EDGE\t{n}\t{k}"
  IO.println ("\n".intercalate (out.qsort (· < ·)).toList)
