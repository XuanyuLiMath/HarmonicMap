module

public import HarmonicMap.SixSphere.SelfAWTwoPair
public import HarmonicMap.SixSphere.SelfAWTwoBound

/-!
# Angular degree two at opposite heights

III.4C.3 of `main.tex`. Pair the two signs of z before using (AW2).
The costs of the first and third angular coordinates are measured
in their isometric normalizations.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symmetric two-height estimate with no parity assumptions on the profiles. -/
theorem self_aw_two_point (V L D : ℝ → E) (θ : E) (hθ : ‖θ‖ ≤ 1) (y : ℝ → ℝ)
    (b Y α z : ℝ) (hz : z ^ 2 ≤ 1) {k p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) :
    let P := fun t : ℝ => 2 * Real.sqrt (1 - t ^ 2) *
      ((selfAWC (-1) b Y (t ^ 2) - α * t * selfAWU (-1) (t ^ 2)) *
        ⟪(1 / 2 : ℝ) • L t, V t⟫ +
       (selfAWC 7 b Y (t ^ 2) - α * t * selfAWU 7 (t ^ 2)) *
        ⟪(Real.sqrt 3 / 2) • D t, V t⟫ + k * y t * ⟪θ, V t⟫)
    let U := (1 / 2 : ℝ) • (V z + V (-z))
    let W := (1 / 2 : ℝ) • (V z - V (-z))
    let S := (1 / 2 : ℝ) • (L z - L (-z))
    let R := (1 / 2 : ℝ) • (L z + L (-z)) - (k / 54) • θ
    let Q := (1 / 2 : ℝ) • (D z + D (-z))
    let T := (1 / 2 : ℝ) • (D z - D (-z))
    let x := z ^ 2
    let r := Real.sqrt (1 - x)
    let M := selfWRSixR b Y
    let l := α ^ 2
    let c := selfAWC (-1) b Y x
    let a := α * z * selfAWU (-1) x
    let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * M + (395 - 76.5 * x) * l * x
    let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * M + (417 - 134.5 * x) * l * x
    let A := (y z + y (-z)) / 2 + c / 108
    let B := (y z - y (-z)) / 2 - a / 108
    |(P z + P (-z)) / 2| ≤
      1.30 * r * ‖S‖ ^ 2 + 5 * ‖R‖ ^ 2 + 11 * (‖Q‖ ^ 2 + ‖T‖ ^ 2) +
        r * ((qE + 37 * p ^ 2) * ‖U‖ ^ 2 + (qO + 52 * p ^ 2) * ‖W‖ ^ 2) +
        (50.61 / 37 * A ^ 2 + 50.61 / 52 * B ^ 2) := by
  intro P U W S R Q T x r M l c a qE qO A B
  let d := selfAWC 7 b Y x
  let e := α * z * selfAWU 7 x
  have he := self_aw_two_pair (V z) (V (-z)) (L z) (L (-z)) (D z) (D (-z)) θ
    c d a e r k (y z) (y (-z))
  have h := self_aw_two_bound U W S R Q T θ hθ b Y α z A B hz hk hk'
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  refine Eq.trans ?_ he
  simp only [P, r, c, d, a, e, x, neg_sq, one_mul, mul_neg, neg_mul]

end HarmonicMap
