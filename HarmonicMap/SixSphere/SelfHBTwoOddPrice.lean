module

public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.SelfEvenCollect
import HarmonicMap.SixSphere.SelfG12Parity
import HarmonicMap.SixSphere.SelfOCAllocation
import Mathlib.Tactic.NormNum

/-!
# Odd round mass and energy in the quadratic angular mode

III.5D.2 of `main.tex`. Separate degrees three and five in both series
before applying the odd allocation from (RE11) to (OC1).
-/

public section

namespace HarmonicMap

private theorem hb_two_odd_split {A : ℕ → ℝ} (hs : Summable A) (h₁ : A 1 = 0)
    (hz : ∀ i, A (2 * i) = 0) :
    (∑' j, A j) = A 3 + A 5 + ∑' i, A (2 * i + 7) := by
  rw [self_g_twelve_parity hs h₁, self_g_twelve_odd_step hs 5]
  simp only [hz, tsum_zero, zero_add, add_assoc]

/-- The odd weights pay for the quadratic mass and the energy above degree three. -/
theorem self_hb_two_odd_price {m : ℕ → ℝ} {M E g a : ℝ} (hm : ∀ j, 0 ≤ m j)
    (hs : HasSum m M) (h₁ : m 1 = 0) (hz : ∀ i, m (2 * i) = 0)
    (he : Summable (fun j => sphericalEigenvalue 6 j * m j))
    (hE : E ≤ ∑' j, sphericalEigenvalue 6 j * m j) (hg : 0 ≤ g) (ha : g ≤ a) :
    13.5 * g * M + 1.44 * g * (E - 24 * M) ≤
      a * (13.5 * m 3 + 51 * m 5 +
        ∑' i, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * m (2 * i + 7)) := by
  have hi : Function.Injective (fun i : ℕ => 2 * i + 7) := fun _ _ h => by simpa using h
  have hM := hs.tsum_eq.symm.trans (hb_two_odd_split hs.summable h₁ hz)
  have hw : (∑' j, sphericalEigenvalue 6 j * m j) =
      sphericalEigenvalue 6 3 * m 3 + sphericalEigenvalue 6 5 * m 5 +
        ∑' i, sphericalEigenvalue 6 (2 * i + 7) * m (2 * i + 7) :=
    hb_two_odd_split he (by simp only [h₁, mul_zero]) (fun i => by simp only [hz, mul_zero])
  rw [hw, show sphericalEigenvalue 6 3 = 24 by norm_num [sphericalEigenvalue],
    show sphericalEigenvalue 6 5 = 50 by norm_num [sphericalEigenvalue]] at hE
  rw [hM]
  refine le_trans ?_ (self_oc_allocation (u := fun i => m (2 * i + 7)) (hm 3) (hm 5)
    (fun i => hm _) (hs.summable.comp_injective hi) (he.comp_injective hi) hg ha)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hE le_rfl)
    (mul_nonneg (by norm_num) hg))

end HarmonicMap
