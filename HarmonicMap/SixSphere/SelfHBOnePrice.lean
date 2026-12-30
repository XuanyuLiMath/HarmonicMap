module

public import HarmonicMap.SixSphere.SelfCylReindex
public import HarmonicMap.SixSphere.SelfCylStartRate
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Even round weights for the first angular mode

III.6A.1 of `main.tex`, (RE11). The eigenvalue at degree two leaves
8.88 after the shift by 5.12. At higher even degrees the energy also
covers the mass with this same coefficient.
-/

public section

namespace HarmonicMap

/-- Pay for the shifted first-mode energy and the remaining mass separately. -/
theorem self_hb_one_price {m : ℕ → ℝ} {M E g a : ℝ}
    (hn : ∀ j, 0 ≤ m j) (hm : HasSum m M) (hz : m 0 = 0)
    (ho : ∀ i, m (2 * i + 1) = 0)
    (hs : Summable (fun j => sphericalEigenvalue 6 j * m j))
    (he : E ≤ ∑' j, sphericalEigenvalue 6 j * m j)
    (hg : 0 ≤ g) (ha : g ≤ a) :
    g * (E - 5.12 * M) + 8.88 * (a - g) * M ≤
      8.88 * a * m 2 + a * ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * m (2 * i + 4) := by
  let B := fun i : ℕ => sphericalEigenvalue 6 (2 * i + 4) * m (2 * i + 4)
  have hb : Summable B :=
    hs.comp_injective (i := fun i => 2 * i + 4) (fun _ _ h => by simpa using h)
  have hE := he.trans (self_cyl_reindex_even hs hb
    (fun i => by rw [ho i, mul_zero]) (fun _ => le_rfl))
  rw [hz, mul_zero, zero_add, show sphericalEigenvalue 6 2 = 14 by
    norm_num [sphericalEigenvalue]] at hE
  have hM : m 2 ≤ M := (hm.summable.le_tsum 2 (fun j _ => hn j)).trans_eq hm.tsum_eq
  have hshift : E - 5.12 * M ≤ 8.88 * m 2 + ∑' i, B i := by
    linarith only [hE, hM]
  have hmass : 8.88 * M ≤ 8.88 * m 2 + ∑' i, B i := by
    have h := self_cyl_reindex_even (hm.summable.mul_left 8.88) hb
      (fun i => by rw [ho i, mul_zero]) (fun i => mul_le_mul_of_nonneg_right
        (le_trans (by norm_num) (self_cyl_lambda_even i)) (hn _))
    rwa [tsum_mul_left, hm.tsum_eq, hz, mul_zero, zero_add] at h
  change _ ≤ 8.88 * a * m 2 + a * ∑' i, B i
  linarith only [mul_le_mul_of_nonneg_left hshift hg,
    mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr ha)]

end HarmonicMap
