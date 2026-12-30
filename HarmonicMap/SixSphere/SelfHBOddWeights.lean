module

public import HarmonicMap.Defs.SelfFO
public import HarmonicMap.Defs.Harmonics
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Zonal weights for the odd round allocation

III.5D.4 of `main.tex`. The coefficients of (FO3) agree with the
three pieces of the odd reflection penalty in (RE11).
-/

public section

namespace HarmonicMap

/-- Split off degrees three and five in the odd zonal series. -/
theorem self_hb_odd_weights {z : ℕ → ℝ} :
    let F := fun i => selfFOWeight (2 * i + 3) * z (2 * i + 3)
    let G := fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * z (2 * i + 7)
    Summable G → Summable F ∧ (∑' i, F i) = 13.5 * z 3 + 51 * z 5 + ∑' i, G i := by
  intro F G hs
  have h : (fun i => F (i + 2)) = G := by
    funext i
    unfold F G selfFOWeight sphericalEigenvalue
    rw [show 2 * (i + 2) + 3 = 2 * i + 7 by omega, ite_eq_right (by omega), ite_eq_right (by omega)]
    push_cast
    ring
  have sf : Summable F := (summable_nat_add_iff 2).mp (h.symm ▸ hs)
  refine ⟨sf, ?_⟩
  rw [← sf.sum_add_tsum_nat_add 2, h, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [F, selfFOWeight]

end HarmonicMap
