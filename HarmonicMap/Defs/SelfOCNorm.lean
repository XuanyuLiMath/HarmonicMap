module

public import HarmonicMap.Defs.SelfOCBlock

/-!
# Weighted bound on the triangular matrix

III.5D.2 and III.5G.2 of `main.tex`. The inputs to this bound
are the six signed scalar entries of (TM), including zeros at
absent coordinates. The last two rows follow (5D.3).
-/

@[expose] public section

namespace HarmonicMap

/-- The squared bound in input order a,b,d,c,e,f. -/
noncomputable def selfOCNorm (even first : Bool) (p : ℕ) (a b d c e f : ℝ) : ℝ :=
  let k : ℝ := if even then 2 / 3 else 1
  let l : ℝ := if even then 4 / 3 else 1
  if first && !even && p == 0 then max (a ^ 2 + 3 * d ^ 2 / 2) (3 * f ^ 2)
  else if first && p == 1 then
    max (a ^ 2 + 11 * b ^ 2 + 2 * (k * d ^ 2))
      (max (1.1 * c ^ 2 + 6 * (k * e ^ 2)) (3 * (l * f ^ 2)))
  else a ^ 2 + b ^ 2 + c ^ 2 + k * d ^ 2 + k * e ^ 2 + l * f ^ 2

end HarmonicMap
