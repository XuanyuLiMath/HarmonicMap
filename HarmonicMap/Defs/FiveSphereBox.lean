module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Basic.Real.Basic

/-!
# The finite box check for the five-sphere

`main.tex` chapter I.5, in natural-number arithmetic. A natural number `x` stands for the real
number `x / boxUnit`; every division is rounded in the safe direction. Compared with the paper:

* the quantities that are affine in `r` (total expense, `M₀`) are evaluated at both ends of the
  `r`-interval instead of mixing the two ends;
* `N₀ H₀` is bounded by its value at the left end of the `r`-interval;
* the last test uses the actual value of `K` (the paper requires `K ≥ 8`), see
  `le_of_moment_bound`;
* the lists `p`, `v` are made increasing by running maxima.

The functions are evaluated by the kernel (`decide +kernel`), so they use only `ℕ`-arithmetic and
structural recursion. No `native_decide`.
-/

@[expose] public section

namespace HarmonicMap

/-- The common denominator `240 · 2²⁴` of all box coordinates. -/
def boxUnit : ℕ := 4026531840

/-- Division rounded up. -/
def ceilDiv (x y : ℕ) : ℕ := (x + y - 1) / y

/-- Newton steps for `√n`, rounded up. -/
def newtonSqrt (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => newtonSqrt n k ((x + n / x) / 2 + 1)

/-- A natural number that is at least `√n`. -/
def sqrtUp (n : ℕ) : ℕ := newtonSqrt n 6 (2 ^ (Nat.log2 n / 2 + 1))

/-- An upper bound for `√(x / boxUnit)`, in units `1 / boxUnit` (the paper's `U`). -/
def rootHi (x : ℕ) : ℕ := sqrtUp (x * boxUnit)

/-- A lower bound for `√(x / boxUnit)`, in units `1 / boxUnit` (the paper's `L`). -/
def rootLo (x : ℕ) : ℕ := x * boxUnit / sqrtUp (x * boxUnit)

/-- A closed box `[a, b] × [l, u] × [j, k]` for `(r, σ, f / r)`, in units `1 / boxUnit`. -/
structure FiveBox where
  /-- left end for `r` -/
  a : ℕ
  /-- right end for `r` -/
  b : ℕ
  /-- left end for `σ` -/
  l : ℕ
  /-- right end for `σ` -/
  u : ℕ
  /-- left end for `f / r` -/
  j : ℕ
  /-- right end for `f / r` -/
  k : ℕ

/-- One row of the test: an upper bound `c` for the coefficient `A_τ(N₀)` and upper bounds `da`,
`db` for the expense at the two ends of the `r`-interval. -/
structure FiveRow where
  /-- bound for the coefficient -/
  c : ℕ
  /-- expense at `r = a` -/
  da : ℕ
  /-- expense at `r = b` -/
  db : ℕ

namespace FiveBox

/-- A lower bound for `ρ` (the paper's `R`). -/
def rhoLo (X : FiveBox) : ℕ := X.a * (boxUnit - X.k) / (7 * boxUnit)

/-- An upper bound for `r (1 - j) / 7` (the paper's `S` at `r = b`). -/
def rhoHi (X : FiveBox) (r : ℕ) : ℕ := ceilDiv (r * (boxUnit - X.j)) (7 * boxUnit)

/-- An upper bound for `f` (the paper's `F_*`). -/
def fHi (X : FiveBox) : ℕ := ceilDiv (X.b * X.k) boxUnit

/-- An upper bound for `M₀ + 1 + t₁` at `r`. -/
def reserve (X : FiveBox) (r : ℕ) : ℕ := 2 * r + 11 * X.rhoHi r + ceilDiv (11 * X.u) 6

end FiveBox

/-- `A_τ(N / boxUnit)` rounded up, `τ = 0`. -/
def boxCoeff0 (N : ℕ) : ℕ := ceilDiv (11 * boxUnit) 6 - 25 * boxUnit * boxUnit / (18 * N)

/-- `A_τ(N / boxUnit)` rounded up, `τ = 1 / 2`. -/
def boxCoeff1 (N : ℕ) : ℕ := ceilDiv (9 * boxUnit) 4 - 50 * boxUnit * boxUnit / (9 * N)

/-- `A_τ(N / boxUnit)` rounded up, `τ = 9 / 8`. -/
def boxCoeff2 (N : ℕ) : ℕ := ceilDiv (133 * boxUnit) 48 - 625 * boxUnit * boxUnit / (72 * N)

/-- `A_τ(N / boxUnit)` rounded up, `τ = 2`. -/
def boxCoeff3 (N : ℕ) : ℕ := ceilDiv (7 * boxUnit) 2 - 25 * boxUnit * boxUnit / (2 * N)

/-- The lower bound `(i (1 + r) - expense) / coefficient` for a partial sum, the minimum over the
two ends of the `r`-interval. -/
def FiveRow.bound (R : FiveRow) (X : FiveBox) (i : ℕ) : ℕ :=
  min (i * (boxUnit + X.a) - R.da) (i * (boxUnit + X.b) - R.db) * boxUnit / R.c

/-- The best of four rows. -/
def rowMax (R0 R1 R2 R3 : FiveRow) (X : FiveBox) (i : ℕ) : ℕ :=
  max (max (R0.bound X i) (R1.bound X i)) (max (R2.bound X i) (R3.bound X i))

namespace FiveBox

/-- The bound for `σ_1 + ⋯ + σ_i` from `eq:subset` with the total expense. -/
def totalRow (X : FiveBox) (i : ℕ) : ℕ :=
  let N := 5 * boxUnit + X.b
  let A := X.rhoHi X.a
  let B := X.rhoHi X.b
  rowMax ⟨boxCoeff0 N, 3 * X.a + 11 * A, 3 * X.b + 11 * B⟩
    ⟨boxCoeff1 N, ceilDiv (7 * X.a + 27 * A) 2, ceilDiv (7 * X.b + 27 * B) 2⟩
    ⟨boxCoeff2 N, ceilDiv (33 * X.a + 133 * A) 8, ceilDiv (33 * X.b + 133 * B) 8⟩
    ⟨boxCoeff3 N, 5 * X.a + 21 * A, 5 * X.b + 21 * B⟩ X i

/-- The bound for `σ_2 + ⋯ + σ_{i+1}` from `eq:subset` and `eq:reserve`; `s` is a lower bound for
`t₁`. -/
def restRow (X : FiveBox) (s i : ℕ) : ℕ :=
  let N := 5 * boxUnit + X.b
  let A := X.reserve X.a - (boxUnit + s)
  let B := X.reserve X.b - (boxUnit + s)
  rowMax ⟨boxCoeff0 N, A, B⟩
    ⟨boxCoeff1 N, ceilDiv (19 * A) 16, ceilDiv (19 * B) 16⟩
    ⟨boxCoeff2 N, ceilDiv (91 * A) 64, ceilDiv (91 * B) 64⟩
    ⟨boxCoeff3 N, ceilDiv (7 * A) 4, ceilDiv (7 * B) 4⟩ X i

end FiveBox

/-- Lower bounds `p i` for `σ_1 + ⋯ + σ_i` and `v i` for `σ_2 + ⋯ + σ_{i+1}`. -/
structure FiveSums where
  /-- bound for the sum of the first entry -/
  p1 : ℕ
  /-- bound for the sum of the first two entries -/
  p2 : ℕ
  /-- bound for the sum of the first three entries -/
  p3 : ℕ
  /-- bound for the sum of the first four entries -/
  p4 : ℕ
  /-- bound for the sum of the first five entries -/
  p5 : ℕ
  /-- bound for the sum of all six entries -/
  p6 : ℕ
  /-- bound for `σ_2` -/
  v1 : ℕ
  /-- bound for `σ_2 + σ_3` -/
  v2 : ℕ
  /-- bound for `σ_2 + σ_3 + σ_4` -/
  v3 : ℕ
  /-- bound for `σ_2 + ⋯ + σ_5` -/
  v4 : ℕ
  /-- bound for `σ_2 + ⋯ + σ_6` -/
  v5 : ℕ

/-- The lists `p`, `v` of the paper, with running maxima. -/
def FiveBox.sums (X : FiveBox) (s : ℕ) : FiveSums :=
  let p1 := max X.l (X.totalRow 1)
  let q2 := max (2 * X.l) (X.totalRow 2)
  let q3 := max (3 * X.l) (X.totalRow 3)
  let q4 := max (4 * X.l) (X.totalRow 4)
  let q5 := max (5 * X.l) (X.totalRow 5)
  let q6 := max (6 * (boxUnit - X.rhoHi X.b)) (X.totalRow 6)
  let v1 := max (max X.l (q2 - X.u)) (X.restRow s 1)
  let v2 := max v1 (max (max (2 * X.l) (q3 - X.u)) (X.restRow s 2))
  let v3 := max v2 (max (max (3 * X.l) (q4 - X.u)) (X.restRow s 3))
  let v4 := max v3 (max (max (4 * X.l) (q5 - X.u)) (X.restRow s 4))
  let v5 := max v4 (max (max (5 * X.l) (q6 - X.u)) (X.restRow s 5))
  let p2 := max p1 (max q2 (p1 + v1))
  let p3 := max p2 (max q3 (p1 + v2))
  let p4 := max p3 (max q4 (p1 + v3))
  let p5 := max p4 (max q5 (p1 + v4))
  let p6 := max p5 (max q6 (p1 + v5))
  ⟨p1, p2, p3, p4, p5, p6, v1, v2, v3, v4, v5⟩

/-- `(25 / 36) s²`, rounded down. -/
def massOf (s : ℕ) : ℕ := 25 * s * s / (36 * boxUnit)

namespace FiveSums

/-- `true` if some `p i` exceeds the bound `i (1 - ρ)`, `e` standing for `1 - ρ`, or `p1 > u`. -/
def tooLarge (P : FiveSums) (u e : ℕ) : Bool :=
  Nat.blt u P.p1 || Nat.blt e P.p1 || Nat.blt (2 * e) P.p2 || Nat.blt (3 * e) P.p3 ||
    Nat.blt (4 * e) P.p4 || Nat.blt (5 * e) P.p5 || Nat.blt (6 * e) P.p6

/-- The paper's `𝓑(p)`. -/
def massAll (P : FiveSums) : ℕ :=
  massOf (rootLo P.p1 + rootLo (P.p2 - P.p1) + rootLo (P.p3 - P.p2) + rootLo (P.p4 - P.p3) +
    rootLo (P.p5 - P.p4) + rootLo (P.p6 - P.p5))

/-- The paper's `𝓑(v)`. -/
def massRest (P : FiveSums) : ℕ :=
  massOf (rootLo P.v1 + rootLo (P.v2 - P.v1) + rootLo (P.v3 - P.v2) + rootLo (P.v4 - P.v3) +
    rootLo (P.v5 - P.v4))

end FiveSums

namespace FiveBox

/-- An upper bound for the quantities subtracted in `eq:momentfive`. -/
def loss (X : FiveBox) (s : ℕ) : ℕ :=
  X.u + ceilDiv (12 * X.fHi) 5 + rootHi (ceilDiv (2 * X.u * X.fHi) boxUnit) +
    rootHi (ceilDiv (252 * (boxUnit - X.rhoLo) *
      min (ceilDiv X.fHi 9) (ceilDiv (X.reserve X.b - (boxUnit + s)) 59)) (5 * boxUnit))

/-- One pass of the test with the lower bound `s` for `t₁`: `none` means that the box is rejected,
`some s'` gives a new lower bound for `t₁`. -/
def pass (X : FiveBox) (s : ℕ) : Option ℕ :=
  let N := 5 * boxUnit + X.b
  let H := 5 * boxUnit - 3 * X.a
  let NH := (5 * boxUnit + X.a) * H
  let D := H - s
  let P := X.sums s
  let B := P.massAll
  let L := P.massRest * boxUnit / D
  let Y := N - L
  let K := L + L * (16 * B * P.p5) / (6 * NH) * boxUnit / D
  let W := boxUnit + 6 * X.rhoLo / 25 - X.loss s
  bif Nat.ble H s || Nat.blt (X.reserve X.b) (boxUnit + s) ||
      P.tooLarge X.u (boxUnit - X.rhoLo) || Nat.blt NH (B * boxUnit) || Nat.blt N L ||
      (Nat.blt (89 * Y) (75 * W) &&
        Nat.blt (200 * Y * Y * boxUnit) (K * W * (75 * W - 89 * Y)))
  then none else some (max s (25 * P.p1 * boxUnit / (36 * Y)))

/-- At most `n` passes starting from the lower bound `s`; `true` means rejected. -/
def reject (X : FiveBox) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, s => match X.pass s with
    | none => true
    | some s' => X.reject n s'

/-- Bisection of the longest side (with weights). -/
def halves (X : FiveBox) : FiveBox × FiveBox :=
  let e1 := 5 * boxUnit * (X.b - X.a)
  let e2 := 5 * boxUnit * (X.u - X.l)
  let e3 := 3 * X.b * (X.k - X.j)
  bif Nat.ble e2 e1 && Nat.ble e3 e1 then
    ({ X with b := (X.a + X.b) / 2 }, { X with a := (X.a + X.b) / 2 })
  else bif Nat.ble e3 e2 then
    ({ X with u := (X.l + X.u) / 2 }, { X with l := (X.l + X.u) / 2 })
  else ({ X with k := (X.j + X.k) / 2 }, { X with j := (X.j + X.k) / 2 })

/-- `true` if every box of the subdivision of depth `< n` is rejected after at most four passes. -/
def clear : ℕ → FiveBox → Bool
  | 0, _ => false
  | n + 1, X => X.reject 4 0 || (clear n X.halves.1 && clear n X.halves.2)

/-- The root box `[1/80, 5/3] × [0, 1] × [0, 1]`. -/
def root : FiveBox := ⟨50331648, 6710886400, 0, boxUnit, 0, boxUnit⟩

/-- The box `X` contains the parameters: `r ∈ [a, b]`, `σ ∈ [l, u]` and `j r ≤ f ≤ k r`. -/
structure Mem (X : FiveBox) (r σ f : ℝ) : Prop where
  /-- left end for `r` -/
  a_le : (X.a : ℝ) ≤ boxUnit * r
  /-- right end for `r` -/
  le_b : boxUnit * r ≤ X.b
  /-- left end for `σ` -/
  l_le : (X.l : ℝ) ≤ boxUnit * σ
  /-- right end for `σ` -/
  le_u : boxUnit * σ ≤ X.u
  /-- left end for `f / r` -/
  j_le : (X.j : ℝ) * r ≤ boxUnit * f
  /-- right end for `f / r` -/
  le_k : boxUnit * f ≤ X.k * r

end FiveBox

end HarmonicMap
