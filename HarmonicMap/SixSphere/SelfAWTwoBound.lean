module

public import HarmonicMap.SixSphere.SelfAWTwoBilin
public import HarmonicMap.SixSphere.SelfAWTwoStrong
public import HarmonicMap.SixSphere.SelfAWTwoTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular estimate at degree two

III.4C.3, (AW2)–(4C.7) of `main.tex`. The four angular fields
already incorporate their isometric identifications with the
degree-two space. The two sources are measured along θ.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem aw_theta_pair (U W θ : E) (hθ : ‖θ‖ ≤ 1) (A B : ℝ) {r k p : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) :
    |2 * r * k * (A * ⟪θ, U⟫ + B * ⟪θ, W⟫)| ≤
      r * (37 * p ^ 2 * ‖U‖ ^ 2 + 52 * p ^ 2 * ‖W‖ ^ 2) +
        (50.61 / 37 * A ^ 2 + 50.61 / 52 * B ^ 2) := by
  have h (X : E) (c : ℝ) : |c * ⟪θ, X⟫| ≤ |c| * ‖X‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hθ)) (abs_nonneg _)
  have h₀ := mul_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hr) hk
  rw [abs_mul, abs_of_nonneg h₀, ← add_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (h U A) (h W B))) h₀)
  simpa only [sq_abs] using self_aw_two_theta hr hr' hk hk' |A| |B| ‖U‖ ‖W‖

private theorem aw_join {s t H r q q' p u w F : ℝ}
    (hs : |s| ≤ H + r * (q * u ^ 2 + q' * w ^ 2))
    (ht : |t| ≤ r * (37 * p ^ 2 * u ^ 2 + 52 * p ^ 2 * w ^ 2) + F) :
    |s + t| ≤ H + r * ((q + 37 * p ^ 2) * u ^ 2 + (q' + 52 * p ^ 2) * w ^ 2) + F := by
  refine ((abs_add_le _ _).trans (add_le_add hs ht)).trans_eq ?_
  ring

/-- The two prices in (4C.7), with the squared radial source densities kept explicit. -/
theorem self_aw_two_bound (U W S R Q T θ : E) (hθ : ‖θ‖ ≤ 1) (b Y α z A B : ℝ)
    (hz : z ^ 2 ≤ 1) {k p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) :
    let x := z ^ 2
    let r := Real.sqrt (1 - x)
    let M := selfWRSixR b Y
    let l := α ^ 2
    let c := selfAWC (-1) b Y x
    let d := selfAWC 7 b Y x
    let a := α * z * selfAWU (-1) x
    let e := α * z * selfAWU 7 x
    let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * M + (395 - 76.5 * x) * l * x
    let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * M + (417 - 134.5 * x) * l * x
    |r * (⟪S, c • W - a • U⟫ + ⟪R, c • U - a • W⟫) +
      Real.sqrt 3 * r * (⟪Q, d • U - e • W⟫ + ⟪T, d • W - e • U⟫) +
      2 * r * k * (A * ⟪θ, U⟫ + B * ⟪θ, W⟫)| ≤
      1.30 * r * ‖S‖ ^ 2 + 5 * ‖R‖ ^ 2 + 11 * (‖Q‖ ^ 2 + ‖T‖ ^ 2) +
        r * ((qE + 37 * p ^ 2) * ‖U‖ ^ 2 + (qO + 52 * p ^ 2) * ‖W‖ ^ 2) +
        (50.61 / 37 * A ^ 2 + 50.61 / 52 * B ^ 2) := by
  intro x r M l c d a e qE qO
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg z))
  exact aw_join ((self_aw_two_bilin U W S R Q T c d a e r hr).trans
    (self_aw_two_strong b Y α z ‖U‖ ‖W‖ ‖S‖ ‖R‖ ‖Q‖ ‖T‖ hz))
    (aw_theta_pair U W θ hθ A B hr hr' hk hk')

end HarmonicMap
