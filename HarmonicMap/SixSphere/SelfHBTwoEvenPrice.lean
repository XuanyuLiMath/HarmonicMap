module

public import HarmonicMap.SixSphere.SelfCylReindex
public import HarmonicMap.SixSphere.SelfCylStartRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Even round weights for the second angular mode

III.6A.1 of `main.tex`, (RE11) and (EC3). At degree two the shift
reduces the eigenvalue 14 to 12.48 minus the spread correction.
The full energy weights suffice from degree four onward.
-/

public section

namespace HarmonicMap

/-- The even spherical penalty pays for the shifted energy of angular degree two. -/
theorem self_hb_two_even_price {m : ℕ → ℝ} {M E a₀ a c : ℝ}
    (hn : ∀ j, 0 ≤ m j) (hm : HasSum m M) (hz : m 0 = 0)
    (ho : ∀ i, m (2 * i + 1) = 0)
    (hs : Summable (fun j => sphericalEigenvalue 6 j * m j))
    (he : E ≤ ∑' j, sphericalEigenvalue 6 j * m j)
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 12.48) :
    a₀ * (E - (1.52 + c) * M) ≤
      a * ((12.48 - c) * m 2 + ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * m (2 * i + 4)) := by
  let B := fun i : ℕ => sphericalEigenvalue 6 (2 * i + 4) * m (2 * i + 4)
  have hb : Summable B :=
    hs.comp_injective (i := fun i => 2 * i + 4) (fun _ _ h => by simpa using h)
  have hE := he.trans (self_cyl_reindex_even hs hb
    (fun i => by rw [ho i, mul_zero]) (fun _ => le_rfl))
  rw [hz, mul_zero, zero_add, show sphericalEigenvalue 6 2 = 14 by
    norm_num [sphericalEigenvalue]] at hE
  have hM : m 2 ≤ M := (hm.summable.le_tsum 2 (fun j _ => hn j)).trans_eq hm.tsum_eq
  have hB : 0 ≤ ∑' i, B i := tsum_nonneg fun i =>
    mul_nonneg (le_trans (by norm_num) (self_cyl_lambda_even i)) (hn _)
  have hshift : E - (1.52 + c) * M ≤ (12.48 - c) * m 2 + ∑' i, B i := by
    linarith only [hE, mul_le_mul_of_nonneg_left hM (add_nonneg (by norm_num : (0 : ℝ) ≤ 1.52) hc)]
  exact (mul_le_mul_of_nonneg_left hshift ha₀).trans
    (mul_le_mul_of_nonneg_right ha (add_nonneg (mul_nonneg (sub_nonneg.mpr hc') (hn 2)) hB))

end HarmonicMap
