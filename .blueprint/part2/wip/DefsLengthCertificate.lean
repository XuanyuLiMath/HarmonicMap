module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Power forms and the length-variance certificate polynomial

For a vector `a : Fin 7 → ℝ` and `k : ℕ`, `powerForm a k ξ = ∑ i, a i ^ k * ξ i ^ 2` is the degree-2
form on `ℝ⁷` with coefficients the `k`-th powers of `a`. On the unit sphere `powerForm a 0 = 1` and
`powerForm (fun i => x i - 1) 1` measures the deviation of the length `φ(ξ)² = ∑ x_i ξ_i²` from `1`.

`lengthCertificate` is the one-variable polynomial `(C)` used in the proof of the variance bound
(E.V) of `main.tex` (lines 3573–3726): a sum of a squared-defect term times `(φ² + ε)³` and a
multiple `lam` of the comparison remainder. Nonnegativity of `lengthCertificate` on `[0, a]` yields a
pointwise bound for `(φ² - 2rφ - c)²` on the sphere after integration by parts.
-/

@[expose] public section

namespace HarmonicMap

/-- `powerForm a k ξ = ∑ i, a i ^ k * ξ i²`, the degree-2 form with coefficients `a i ^ k`. -/
noncomputable def powerForm (a : Fin 7 → ℝ) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  ∑ i, a i ^ k * ξ i ^ 2

/-- The certificate polynomial `(C)` in the variable `φ` (`main.tex` lines 3573–3726). Here `t = φ²`,
`u = φ² + ε`, `s = φ² - 1`; the first summand is `(e0 + e1 s + q0 s² + q1 s³ + q2 s⁴ -
(φ² - 2rφ - c)²) u³` and the second is `lam` times the comparison remainder in `s` and `d`. -/
noncomputable def lengthCertificate (r c ε lam e0 e1 q0 q1 q2 d φ : ℝ) : ℝ :=
  (e0 + e1 * (φ ^ 2 - 1) + q0 * (φ ^ 2 - 1) ^ 2 + q1 * (φ ^ 2 - 1) ^ 3 + q2 * (φ ^ 2 - 1) ^ 4
      - (φ ^ 2 - 2 * r * φ - c) ^ 2) * (φ ^ 2 + ε) ^ 3
    + lam * (-(5 / 2) * (φ ^ 2 - 1) * (φ ^ 2 + ε) ^ 2
      - (2 * φ ^ 2 - 1) * (1 + d - φ ^ 2) * (φ ^ 2 + ε) - 4 / 7 * φ ^ 2 * (1 + d - φ ^ 2) ^ 2)

end HarmonicMap
