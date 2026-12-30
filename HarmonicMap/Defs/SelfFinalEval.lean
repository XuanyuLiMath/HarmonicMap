module

public import HarmonicMap.Defs.SelfFinalPoly
public import Mathlib.Basic.Real.Basic

/-!
# Values of the polynomials in the last finite check

III.8.6 of `main.tex`: the value of a polynomial at a real point, the average with the Bernstein
weights of degree `(4, 2)`, and the form in (8.11) plus `k B₁` as a linear function of the data
(8.15).
-/

@[expose] public section

namespace HarmonicMap

/-- Value of a row at `x`. -/
def rowEval (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: a => c + x * rowEval x a

/-- Value of a list of rows at `(x, y)`. -/
def rowsEval (x y : ℝ) : List (List ℚ) → ℝ
  | [] => 0
  | r :: a => rowEval x r + y * rowsEval x y a

/-- Value of a polynomial at `(x, y)`. -/
def PairPoly.eval (x y : ℝ) (q : PairPoly) : ℝ := rowsEval x y q.rows

/-- The average of the values `F i j` with the Bernstein weights of degree `(4, 2)`; `u, v` and
`w, z` are the barycentric coordinates in the two intervals. -/
def bernSum (u v w z : ℝ) (F : ℕ → ℕ → ℝ) : ℝ :=
  let S := fun j => u ^ 4 * F 0 j + 4 * u ^ 3 * v * F 1 j + 6 * u ^ 2 * v ^ 2 * F 2 j +
    4 * u * v ^ 3 * F 3 j + v ^ 4 * F 4 j
  w ^ 2 * S 0 + 2 * w * z * S 1 + z ^ 2 * S 2

/-- The form in (8.11) plus `k B₁` at fixed dual variables `U, V, e₁, e₂, e₃`, multiplied out in the
data of (8.15). Here `h` stands for `p g`, and `σ` is the sign of `Y`. -/
def finalForm (x z σ U V e₁ e₂ e₃ g h Z T s w S A B C : ℝ) : ℝ :=
  A * x ^ 2 + B * z ^ 2 - C * (x * z) -
    (T * (1.448 * e₁) + g * (0.187 * e₁) - Z * e₁ ^ 2 - T * (38.72 * e₁ ^ 2) + g * (0.134 * e₂) -
      18.5 * e₂ ^ 2 - g * (38.72 * e₂ ^ 2) + S * e₃ - 47.25 * e₃ ^ 2 - g * (11.68 * e₃ ^ 2)) -
    (T * (0.102 * U) - w * (0.116 * U) + 0.008 * U +
      g * ((31.1 * x ^ 2 + (4.4 - 62.5 * σ) * (x * z) + 26 * z ^ 2) * U) +
      h * ((5.5 * x ^ 2 + 15.2 * (x * z)) * U) + T * (1.120 * V) +
      g * ((-2.3 * x ^ 2 + (2.8 - 12.5 * σ) * (x * z) + 5 * z ^ 2) * V) +
      h * ((1.1 * x ^ 2 + 3.3 * (x * z)) * V) -
      (Z * U ^ 2 + 22.87 * U ^ 2 - 65.32 * (U * V) + Z * V ^ 2 + 46.4 * V ^ 2 + s * (7.12 * V ^ 2)))

end HarmonicMap
