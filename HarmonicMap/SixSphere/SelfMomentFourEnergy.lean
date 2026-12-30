module

public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Odd energy retained from degree seven

III.3E.3, `main.tex` lines 13247–13258. The eigenvalues from degree
seven onward are at least 84. Even at the weak block multiplier,
the odd tail therefore retains three fifths of its energy.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The common odd tail estimate for both target blocks in (M.4). -/
theorem self_moment_four_energy (V : ℕ → Fin 7 → 𝓛)
    (hN : Summable (fun i => selfOddMass (V i)))
    (hE : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (V i)))
    {t : ℝ} (ht : 0.671 ≤ t) :
    0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (V (i + 2))) ≤
      t * (∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) *
        selfOddMass (V (i + 2))) := by
  have sn := (summable_nat_add_iff 2).mpr hN
  have se : Summable (fun i => sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (V (i + 2))) :=
    (summable_nat_add_iff 2).mpr hE
  have sz : Summable (fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) *
      selfOddMass (V (i + 2))) := by
    refine ((se.mul_left 2.33).sub (sn.mul_left 47.78)).congr fun i => ?_
    rw [sub_mul, mul_assoc]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine (se.mul_left 0.60).tsum_le_tsum (fun i => ?_) (sz.mul_left t)
  have he : 84 ≤ sphericalEigenvalue 6 (2 * i + 7) :=
    le_trans (by norm_num [sphericalEigenvalue]) (eig6_mono (i := 7) (by omega))
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_trans (by linarith only [he])
    (mul_le_mul_of_nonneg_right ht (by linarith only [he]))

end HarmonicMap
