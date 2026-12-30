module

public import HarmonicMap.SixSphere.SelfPairAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transferring the radial derivative in (HT2)

III.2C.4, `main.tex` lines 11444–11482. The two placements of
the derivative differ from the original integrand by divergences.
Their average is independent of the parity correction.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

variable (i : ℕ) {t : ℝ} (ht : t ≠ 0) (δ : ℝ) (J M d D P : 𝔽) (x y X Y : 𝓑)

include ht

/-- Putting the derivative on the first input adds twice the divergence of I₂. -/
theorem self_pair_left :
    selfPairLeft i t δ J M d D P x y X = selfPairRaw i t J M d D P x y X Y +
      2 * selfPairDiv t d D P y x Y X := by
  simp only [selfPairLeft, selfPairRaw, selfPairDiv, self_pair_skew]
  simp only [self_pair_form,
    self_pair_add, self_pair_sub, self_pair_smul, self_pair_shift_left, self_pair_shift_right]
  field_simp
  ring

/-- Putting the derivative on the second input adds twice the divergence of I₁. -/
theorem self_pair_right :
    selfPairRight i t δ J M d D P x y Y = selfPairRaw i t J M d D P x y X Y +
      2 * selfPairDiv t d D P x y X Y := by
  simp only [selfPairRight, selfPairRaw, selfPairDiv, self_pair_skew]
  simp only [self_pair_form,
    self_pair_add, self_pair_sub, self_pair_smul, self_pair_shift_left, self_pair_shift_right]
  field_simp
  ring

/-- Averaging the two placements removes both δ and P_d. -/
theorem self_pair_average :
    2 * selfPairAverage i t J M d D x y X Y =
      selfPairLeft i t δ J M d D P x y X + selfPairRight i t δ J M d D P x y Y := by
  rw [self_pair_left i ht δ J M d D P x y X Y, self_pair_right i ht δ J M d D P x y X Y]
  simp only [selfPairAverage, selfPairRaw, selfPairDiv, self_pair_skew]
  simp only [self_pair_form, self_pair_add, self_pair_sub, self_pair_smul]
  ring

end HarmonicMap
