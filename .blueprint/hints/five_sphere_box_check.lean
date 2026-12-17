-- Port of `reject` / `verify` (the five-sphere box check, Python block at the end of main.tex) to Lean, 2026-12-17.
-- `#eval count 36 0 root` gives [331, 2095, 0, 8093, 0, 28], the counts of main.tex I.5 (undecided 0, depth 28).
-- `decide +kernel` checked a 50-box subtree in 22 s with axioms [propext, Classical.choice, Quot.sound] (no native_decide).
-- Unoptimized (Rat arithmetic); its soundness with respect to the analysis is not proved.
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
-- port of `reject` / `verify` from the Python block of main.tex, fuel-recursive
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f+1, n, x => let y := (x + n / x) / 2; if y < x then isqrtAux f n y else x
def isqrt (n : Nat) : Nat := if n = 0 then 0 else isqrtAux 200 n (2 ^ (Nat.log2 n / 2 + 1))
def lo (x : Rat) : Rat := mkRat (isqrt (10^10 * x.num.toNat / x.den)) (10^5)
def up (x : Rat) : Rat := lo x + mkRat 1 (10^5)
def massP (p : List Rat) : Rat := mkRat 25 36 * ((List.zipWith (fun x y => lo (y - x)) p (p.drop 1)).foldl (· + ·) 0) ^ 2
def mx (a b : Rat) : Rat := if a < b then b else a
def mn (a b : Rat) : Rat := if a < b then a else b
structure Box where (a b l u j k : Rat)
def rows (N _a b S : Rat) : List (Rat × Rat × Rat) :=
  [0, 1, mkRat 3 2, 2].map fun z => let t := z*z/2
    ((11+5*t)/6 - 25*(1+z)^2/(18*N), (3+t)*b+(11+5*t)*S, 1+3*t/8)
def pass (X : Box) (N H R S F : Rat) (rw : List (Rat × Rat × Rat)) (t : Rat) : Nat × Rat :=
  let D := H - t
  let M := 2*X.b-1+11*S+11*X.u/6-t
  if D ≤ 0 ∨ M < 0 then (1, t) else
  let best (g : Rat × Rat × Rat → Rat) (s : Rat) : Rat := rw.foldl (fun m r => mx m (g r)) s
  let p0 : List Rat := (List.range 6).map fun (n : Nat) => let i : Rat := (n : Rat) + 1
    best (fun r => (i*(1+X.a)-r.2.1)/r.1) (i*X.l)
  let p0 := p0.take 5 ++ [mx (p0.getD 5 0) (6*(1-S))]
  let p1 := p0.getD 0 0
  if X.u < p1 then (1, t) else
  let v : List Rat := (List.range 5).map fun (i : Nat) => let iq : Rat := (i : Rat) + 1
    best (fun r => (iq*(1+X.a)-r.2.2*M)/r.1) (mx (iq*X.l) (p0.getD (i+1) 0 - X.u))
  let p : List Rat := p1 :: List.zipWith (fun q w => mx q (p1 + w)) (p0.drop 1) v
  if ((List.range 6).any fun (i : Nat) => decide (((i+1 : Nat) : Rat) * (1-R) < p.getD i 0)) then (1, t) else
  let B := massP (0 :: p)
  if N*H < B then (2, t) else
  let L := massP (0 :: v) / D
  let Y := N - L
  if Y ≤ 0 then (3, t) else
  let K := L*(1+16*B*p.getD 4 0/(6*N*H*D))
  let W := 1+mkRat 6 25*R-X.u-mkRat 12 5*F-up (2*X.u*F) - up (mkRat 252 5*(1-R)*mn (F/9) (M/59))
  if 8 ≤ K ∧ mkRat 96 67*Y < W then (4, t) else (0, mx t (25*p1/(36*Y)))
def reject (X : Box) : Nat :=
  let N := 5+X.b; let H := 5-3*X.a
  let R := X.a*(1-X.k)/7; let S := X.b*(1-X.j)/7; let F := X.b*X.k
  let rw := rows N X.a X.b S
  let r1 := pass X N H R S F rw 0
  if r1.1 ≠ 0 then r1.1 else
  let r2 := pass X N H R S F rw r1.2
  if r2.1 ≠ 0 then r2.1 else (pass X N H R S F rw r2.2).1
def split (X : Box) : Box × Box :=
  let e1 := 5*(X.b-X.a); let e2 := 3*(X.u-X.l); let e3 := 3*X.b*(X.k-X.j)
  if e2 ≤ e1 ∧ e3 ≤ e1 then let m := (X.a+X.b)/2; ({X with b := m}, {X with a := m})
  else if e3 ≤ e2 then let m := (X.l+X.u)/2; ({X with u := m}, {X with l := m})
  else let m := (X.j+X.k)/2; ({X with k := m}, {X with j := m})
/-- counts (1,2,3,4), undecided, max depth -/
def count : Nat → Nat → Box → List Nat
  | 0, d, X => let r := reject X; if r = 0 then [0,0,0,0,1,d] else ((List.range 4).map fun i => if r = i+1 then 1 else 0) ++ [0, d]
  | f+1, d, X => let r := reject X
    if r ≠ 0 then ((List.range 4).map fun i => if r = i+1 then 1 else 0) ++ [0, d] else
    let s := split X; let x := count f (d+1) s.1; let y := count f (d+1) s.2
    (List.zipWith (· + ·) (x.take 5) (y.take 5)) ++ [max (x.getD 5 0) (y.getD 5 0)]
/-- boolean version for the kernel -/
def clear : Nat → Box → Bool
  | 0, X => reject X != 0
  | f+1, X => if reject X != 0 then true else let s := split X; clear f s.1 && clear f s.2
def root : Box := ⟨mkRat 1 80, mkRat 5 3, 0, 1, 0, 1⟩
#eval count 36 0 root
