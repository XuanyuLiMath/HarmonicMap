module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.Defs.SelfChain
import HarmonicMap.SixSphere.SelfChainNorm
import HarmonicMap.SixSphere.SelfChainWeight
import HarmonicMap.SixSphere.SelfModeLine
import HarmonicMap.Sphere.DirStep

/-!
# Bound for the tangential complement of (TM)

III.2C.3, `main.tex` lines 11424–11442. The scalar raising estimate
applies coordinatewise to the product pairing. Tangentiality alone
eliminates the other two terms of the adjacent interaction.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The bound for the complementary block holds for every pair of tangential fields. -/
theorem self_mode_complement_bound {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ} {b c : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 i) (hc : ∀ k, c k ∈ sphericalHarmonic 5 (i + 1))
    (hbz : selfModeContract b = 0) (hcz : selfModeContract c = 0) (w d e : ℝ) :
    |selfModeInteraction (w • a) (d • a) (e • a) b c| ≤
      selfChainWeight i 0 * |w| * Real.sqrt (∑ k, ‖b k‖ ^ 2) * Real.sqrt (∑ k, ‖c k‖ ^ 2) := by
  rw [self_mode_line, hbz, hcz, inner_zero_left, inner_zero_left, mul_zero, mul_zero,
    add_zero, add_zero, abs_mul, mul_comm (selfChainWeight i 0) |w|,
    mul_assoc (|w| * _), mul_assoc |w|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg w)
  unfold selfModeProduct
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hw := (self_chain_pos (Nat.zero_le i)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_mul_le_sqrt_mul_sqrt univ (fun k => ‖b k‖) (fun k => ‖c k‖)) hw)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sphereMul_symm, ← inner_dirStep_left (i + 1) a (b k) (hc k), ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (self_chain_norm ha i (hb k)) (norm_nonneg _))

end HarmonicMap
