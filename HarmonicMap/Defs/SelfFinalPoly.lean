module

public import Mathlib.Data.Rat.Init

/-!
# Polynomials with rational coefficients for the last finite check

III.8.6 of `main.tex`. A polynomial in `p` and `g` is a list of rows, one for each power of `g`,
and a row is the list of the coefficients of the powers of `p`. All functions are structural
recursions on lists over `ℚ`, so that the kernel can evaluate them (`decide +kernel`; no
`native_decide`).
-/

@[expose] public section

namespace HarmonicMap

/-- Sum of two rows. -/
def rowAdd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: rowAdd a b

/-- Multiple of a row. -/
def rowSmul (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | x :: a => (c * x) :: rowSmul c a

/-- Product of two rows. -/
def rowMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: a, b => rowAdd (rowSmul x b) (0 :: rowMul a b)

/-- Sum of two polynomials. -/
def rowsAdd : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => rowAdd x y :: rowsAdd a b

/-- Product of a polynomial with a row. -/
def rowsSmul (r : List ℚ) : List (List ℚ) → List (List ℚ)
  | [] => []
  | x :: a => rowMul r x :: rowsSmul r a

/-- Product of two polynomials. -/
def rowsMul : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], _ => []
  | x :: a, b => rowsAdd (rowsSmul x b) ([] :: rowsMul a b)

/-- A polynomial in `p` and `g` with rational coefficients. -/
structure PairPoly where
  /-- the coefficients, by powers of `g` and then of `p` -/
  rows : List (List ℚ)

namespace PairPoly

instance : Add PairPoly := ⟨fun a b => ⟨rowsAdd a.rows b.rows⟩⟩
instance : Mul PairPoly := ⟨fun a b => ⟨rowsMul a.rows b.rows⟩⟩
instance : Sub PairPoly := ⟨fun a b => ⟨rowsAdd a.rows (rowsSmul [-1] b.rows)⟩⟩

/-- The constant polynomial. -/
def const (c : ℚ) : PairPoly := ⟨[[c]]⟩

/-- The polynomial `p`. -/
def varP : PairPoly := ⟨[[0, 1]]⟩

/-- The polynomial `g`. -/
def varG : PairPoly := ⟨[[], [1]]⟩

/-- The degree is at most `4` in `p` and at most `2` in `g`. -/
def degOk (a : PairPoly) : Bool :=
  Nat.ble a.rows.length 3 && a.rows.all fun r => Nat.ble r.length 5

end PairPoly

/-- Pairing of a row with the values of the powers. -/
def rowDot : List ℚ → List ℚ → ℚ
  | x :: P, c :: a => c * x + rowDot P a
  | _, _ => 0

/-- Pairing of a polynomial with the values of the powers of `p` and of `g`. -/
def rowsDot (P : List ℚ) : List ℚ → List (List ℚ) → ℚ
  | y :: G, r :: a => rowDot P r * y + rowsDot P G a
  | _, _ => 0

/-- The Bernstein coefficients of `1, p, …, p⁴` in degree four on `[a, b]`, at the index `i`. -/
def bernFour (a b : ℚ) : ℕ → List ℚ
  | 0 => [1, a, a * a, a * a * a, a * a * a * a]
  | 1 => [1, (3 * a + b) / 4, (a * a + a * b) / 2, (a * a * a + 3 * (a * a * b)) / 4, a * a * a * b]
  | 2 => [1, (a + b) / 2, (a * a + 4 * (a * b) + b * b) / 6, (a * a * b + a * b * b) / 2,
      a * a * b * b]
  | 3 => [1, (a + 3 * b) / 4, (b * b + a * b) / 2, (b * b * b + 3 * (a * b * b)) / 4, a * b * b * b]
  | _ => [1, b, b * b, b * b * b, b * b * b * b]

/-- The Bernstein coefficients of `1, g, g²` in degree two on `[a, b]`, at the index `j`. -/
def bernTwo (a b : ℚ) : ℕ → List ℚ
  | 0 => [1, a, a * a]
  | 1 => [1, (a + b) / 2, a * b]
  | _ => [1, b, b * b]

end HarmonicMap
