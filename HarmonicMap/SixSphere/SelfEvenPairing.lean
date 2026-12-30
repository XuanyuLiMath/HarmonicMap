module

public import HarmonicMap.SixSphere.SelfREPairing
public import HarmonicMap.SixSphere.SelfOddPair
import HarmonicMap.SixSphere.DegreeCoupling
import HarmonicMap.Analysis.QuadraticLadder

/-!
# The full pairing of degrees two and four

III.3C.2, `main.tex` lines 12469–12510. The scalar and rotation
terms act in the same target frame. Only their sum is projected
before completing the square.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Combine the scalar and skew pairings before projecting onto degree four. -/
theorem self_even_pairing {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (w : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (J h : ℝ) :
    let D := fun i => J * (1 - x i) + w i
    let V := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    J * weightedPair u 2 +
      (∑ r, ⟪selfREField e (Matrix.diagonal w) b h (V 2) r, V 4 r⟫) =
      ∑ r, ⟪selfREField e (Matrix.diagonal D) b h (V 2) r, V 4 r⟫ := by
  intro D V
  let A := quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
  have he : weightedPair u 2 = ∑ r, ⟪A (V 2 r), V 4 r⟫ :=
    (integral_lengthDefect_inner hF hs 2 4).trans (self_g_eighteen_target_pair hu f 2 4 A).symm
  rw [he, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← real_inner_smul_left, ← inner_add_left, self_re_field_diagonal, self_re_field_diagonal]
  unfold A
  simp only [quadraticOp_apply, D, add_smul, mul_smul, sum_add_distrib, smul_sum, add_sub_assoc]

/-- Complete the square using only the fourth harmonic of the field. -/
theorem self_even_square (F W : Fin 7 → 𝓛) (hW : ∀ i, W i ∈ sphericalHarmonic 6 4)
    {K : ℝ} (hK : 0 < K) :
    2 * (∑ r, ⟪F r, W r⟫) ≤
      (∑ r, ‖(sphericalHarmonic 6 4).starProjection (F r)‖ ^ 2) / K +
        K * ∑ r, ‖W r‖ ^ 2 := by
  refine self_odd_young (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hK.le)
    (mul_nonneg hK.le (sum_nonneg fun _ _ => sq_nonneg _)) ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
  exact self_odd_pair_sq 4 F W hW

end HarmonicMap
