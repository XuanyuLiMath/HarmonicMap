module

public import HarmonicMap.SixSphere.SelfWJDual
public import HarmonicMap.SixSphere.SelfHTCoefficient
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector bounds for the interactions inside the high angular modes

III.5B.2 of `main.tex`. In the first norm of the symmetric product
the odd powers of the radius cancel between J and M. Both norms
use the dual weights of the same two strong moments as in (WJ).
-/

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem ht_vector_sq (b v : E) (x y : ℝ) :
    ‖x • b + y • v‖ ^ 2 ≤
      (x ^ 2 / 12 + y ^ 2 / 160) * (12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs x, ← sq_abs y]
  linarith only [sq_nonneg (12 * |y| * ‖b‖ - 160 * |x| * ‖v‖)]

private theorem ht_vector_sum (b v : E) (r : ℝ) :
    let s := r ^ 2
    let k := 1 + 0.10 * (1 - s)
    let U_b := 289.7275 - 194.686975 * s - 247.43935 * s ^ 2 + 0.406725 * s ^ 3
    let U_v := 102.4 - 100.71625 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3
    selfWJCoeffB r • b + selfWJCoeffV r • v +
      (63.75 * r * k) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v) = U_b • b + U_v • v := by
  intro s k U_b U_v
  have h₁ : U_b = selfWJCoeffB r + 63.75 * r * k * 0.74 := by
    unfold U_b k s selfWJCoeffB selfWJD
    ring
  have h₂ : U_v = selfWJCoeffV r - 63.75 * r * k * 4.25 := by
    unfold U_v k s selfWJCoeffV selfWJD
    ring
  rw [h₁, h₂]
  module

/-- The trace, derivative and symmetric interaction bounds used in (HT). -/
theorem self_ht_vectors (b v : E) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let x := 1 - r ^ 2
    let d₁ := (8 + 1.5 * x) • b + (8 : ℝ) • v
    let Dd := (13 + 6 * x) • b + (16 : ℝ) • v
    let M := (63.75 * r * (1 + 0.10 * x)) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    ‖d₁‖ ≤ 2.82 * Real.sqrt σ ∧ ‖Dd‖ ^ 2 ≤ 31.7 * σ ∧
      (‖J + M - (5 : ℝ) • d₁‖ + ‖M - (5 : ℝ) • d₁‖) / 2 ≤ 43.5 * Real.sqrt σ := by
  intro σ x d₁ Dd M J
  have hs : 0 ≤ σ := by unfold σ; positivity
  have hx : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr hr')
  have hx' : x ≤ 1 := sub_le_self _ (sq_nonneg r)
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hs]
    refine (ht_vector_sq b v (8 + 1.5 * x) 8).trans (mul_le_mul_of_nonneg_right ?_ hs)
    linarith only [hx', mul_le_mul_of_nonneg_left hx' hx]
  · refine (ht_vector_sq b v (13 + 6 * x) 16).trans (mul_le_mul_of_nonneg_right ?_ hs)
    linarith only [hx', mul_le_mul_of_nonneg_left hx' hx]
  let s := r ^ 2
  let k := 1 + 0.10 * x
  let U_b := 289.7275 - 194.686975 * s - 247.43935 * s ^ 2 + 0.406725 * s ^ 3
  let U_v := 102.4 - 100.71625 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3
  let A := U_b - 40 - 7.5 * x
  let C := U_v - 40
  let D := 47.175 * r * k - 40 - 7.5 * x
  let F := (-270.9375) * r * k - 40
  have hJ : J + M = U_b • b + U_v • v := ht_vector_sum b v r
  have h₁ : J + M - (5 : ℝ) • d₁ = A • b + C • v := by
    rw [hJ]
    unfold d₁ A C
    module
  have h₂ : M - (5 : ℝ) • d₁ = D • b + F • v := by
    unfold M d₁ D F k
    module
  have h (p q : ℝ) :
      ‖p • b + q • v‖ ≤ Real.sqrt (p ^ 2 / 12 + q ^ 2 / 160) * Real.sqrt σ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs]
    exact ht_vector_sq b v p q
  rw [h₁, h₂]
  refine (div_le_div_of_nonneg_right (add_le_add (h A C) (h D F)) (by norm_num)).trans ?_
  rw [← add_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (self_ht_coefficient hr hr') (Real.sqrt_nonneg _)

end HarmonicMap
