-- Direct theorem-to-theorem edges of the compiled proofs of the projection bounds (main.tex II.A.3). Like edges.lean, for these files only.
-- Run with `lake env lean .blueprint/edgesProjection.lean` after a build of HarmonicMap.SixSphere.Projection.
module

import all HarmonicMap.Analysis.IntegralCauchySchwarz
import all HarmonicMap.LinearAlgebra.PlaneRotation
import all HarmonicMap.Link.SingularValues
import all HarmonicMap.SixSphere.ProjectionScalar
import all HarmonicMap.SixSphere.ProjectionTrace
import all HarmonicMap.SixSphere.Projection

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let inProject (n : Name) : Bool := (`HarmonicMap).isPrefixOf n || n == `HarmonicMap
  let isThm (n : Name) : Bool := match env.find? n with
    | some (.thmInfo _) | some (.axiomInfo _) =>  -- theorems of modules not imported with `all` appear as axioms
        inProject n && !n.isInternalDetail && !(n.getString!).startsWith "congr_simp"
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
