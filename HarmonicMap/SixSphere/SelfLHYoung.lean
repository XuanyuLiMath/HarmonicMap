module

public import HarmonicMap.SixSphere.SelfLHNorm
import HarmonicMap.SixSphere.SelfHTTrace
import HarmonicMap.SixSphere.SelfTwoBThreeScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise cost of the angular quadratic pairing

III.6B.1 of `main.tex`, (EV3). The factor 36 in Young's inequality
matches the radial spectral gap after removing the two low modes.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓑" => Fin 6 → Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lh_young_scalar (p f x Y : ℝ) {τ : ℝ} (hτ : 0 < τ) (hY : 0 ≤ Y)
    (hx : x ^ 2 ≤ f ^ 2 * Y) :
    2 * (7.114 * p) * x ≤ 1.406 * p ^ 2 / τ * f ^ 2 + τ * (36 * Y) := by
  let A := 1.406 * p ^ 2 / τ * f ^ 2
  let B := τ * (36 * Y)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = 4 * 7.114 ^ 2 * p ^ 2 * x ^ 2 := by ring
    _ ≤ 4 * 7.114 ^ 2 * p ^ 2 * (f ^ 2 * Y) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ 4 * (1.406 * 36) * p ^ 2 * (f ^ 2 * Y) := by gcongr; norm_num
    _ = 4 * A * B := by unfold A B; field_simp
    _ ≤ (A + B) ^ 2 := by linarith only [sq_nonneg (A - B)]

/-- Young's inequality for the mean against the spread multiplier on angular degree two. -/
theorem self_lh_young (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (f : 𝔽) (Y : 𝓑)
    {τ : ℝ} (hτ : 0 < τ) :
    let p := 52 * ‖S‖ / 6.85
    |216 * ⟪selfModeContract (selfLBField S), selfModeAxis f Y⟫| ≤
      1.406 * p ^ 2 / τ * ‖f‖ ^ 2 + τ * (36 * ∑ i, ‖Y i‖ ^ 2) := by
  intro p
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 216)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)).trans ?_
  rw [self_lh_norm S hs ht, ← mul_assoc]
  refine le_trans ?_ (lh_young_scalar p ‖f‖ _ _ hτ (by positivity) (self_ht_axis_norm f Y))
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hp : 54 * ‖S‖ ≤ 7.114 * p := self_axes_multiplier (norm_nonneg _)
  linarith only [hp]

end HarmonicMap
