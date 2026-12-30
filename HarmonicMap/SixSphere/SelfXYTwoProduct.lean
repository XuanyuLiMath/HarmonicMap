module

public import HarmonicMap.SixSphere.SelfXYTwoPrice
public import HarmonicMap.SixSphere.SelfXYTwoSteps
public import HarmonicMap.SixSphere.SelfXYTwoPair
public import HarmonicMap.SixSphere.SelfXYTwoSum
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Positivity

/-!
# Multiplication by a unit angular coordinate in (XY2)

III.4C.1, `main.tex` lines 14628–14641. The input to each scalar
degree is bounded by the angular energy of its distinct preimages.
Use Parseval to sum the squared costs of the product.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The uniform factor 1.5 for the coordinate multiplier on the weighted scalar sequence. -/
theorem self_xy_two_product {a : 𝔽} (ha : ‖a‖ = 1) (φ : 𝓛) (E : ℕ → ℝ)
    (he : Summable E) (hn : ∀ i, 0 ≤ E i)
    (hφ : ∀ i, ‖(sphericalHarmonic 5 i).starProjection φ‖ ^ 2 ≤ selfXYFactor i * E i) :
    ‖sphereMul 5 a φ‖ ^ 2 ≤ 1.5 * ∑' i, E i := by
  let F := fun i => (sphericalHarmonic 5 i).starProjection φ
  have hf (i) : F i ∈ sphericalHarmonic 5 i := Submodule.starProjection_apply_mem _ _
  let G := sphereMul 5 a φ
  let X := fun i => ‖(sphericalHarmonic 5 i).starProjection G‖ ^ 2
  let A := fun i => selfXYUp i * ‖F i‖ ^ 2
  let B := fun i => selfXYDown i * ‖F i‖ ^ 2
  have hs : HasSum X (‖sphereMul 5 a φ‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hasSum_inner_starProjection (d := 5) G G
  rw [← hs.tsum_eq]
  refine self_xy_two_sum A B E X (fun i => mul_nonneg (self_xy_two_nonneg i).1 (sq_nonneg _))
    (fun i => mul_nonneg (self_xy_two_nonneg i).2.1 (sq_nonneg _))
    (fun i => sq_nonneg _) he ?_ ?_ ?_
  · unfold X G B
    rw [self_xy_two_zero, show selfXYDown 1 = selfChainWeight 0 0 ^ 2 by
      norm_num [selfXYDown]]
    exact self_xy_two_lower ha 0 (hf 1)
  · intro i
    unfold X G
    rw [self_xy_two_succ]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    exact self_xy_two_pair i _ _ _ _ (self_xy_two_steps ha i (hf i))
      (self_xy_two_lower ha (i + 1) (hf (i + 2)))
  · intro i
    unfold A B
    rw [← add_mul]
    have hi := self_xy_two_nonneg i
    refine (mul_le_mul_of_nonneg_left (hφ i) (add_nonneg hi.1 hi.2.1)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (self_xy_two_price i) (hn i)

end HarmonicMap
