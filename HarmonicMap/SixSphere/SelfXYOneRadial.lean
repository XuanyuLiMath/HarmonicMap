module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Integrating the seventh-column estimates

III.4C.1, `main.tex` lines 14643–14675. Both squared bounds use
the same angular and axial energy combination from (4C.1).
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- The integrated bounds for the full field and for its angular mean. -/
theorem self_xy_one_radial {ν : Measure ℝ} (j : ℝ) {N X D G L M : ℝ → ℝ}
    (iN : Integrable N ν) (iX : Integrable X ν) (iD : Integrable D ν)
    (iG : Integrable G ν) (iL : Integrable L ν) (iM : Integrable M ν)
    (hN : (∫ t, N t ∂ν) ≤ 0.074) (hX : (∫ t, X t ∂ν) ≤ 1.91 ^ 2)
    (hD : (∫ t, D t ∂ν) + 0.6 * (∫ t, G t ∂ν) ≤ 0.48)
    (hL : ∀ᵐ t ∂ν, L t ≤ (3.13 * X t + 50.2 * N t + 54.45 * (D t + 0.6 * G t)) * j ^ 2)
    (hM : ∀ᵐ t ∂ν, M t ≤ (9 * N t + 8.76 * (D t + 0.6 * G t)) * j ^ 2) :
    (∫ t, L t ∂ν) ≤ 6.43 ^ 2 * j ^ 2 ∧ (∫ t, M t ∂ν) ≤ 2.21 ^ 2 * j ^ 2 := by
  let H := fun t => D t + 0.6 * G t
  have ih : Integrable H ν := iD.add (iG.const_mul _)
  have hh : (∫ t, H t ∂ν) ≤ 0.48 := by
    unfold H
    rw [integral_add iD (iG.const_mul _), integral_const_mul]
    exact hD
  constructor
  · have ia : Integrable (fun t => 3.13 * X t + 50.2 * N t) ν :=
      (iX.const_mul _).add (iN.const_mul _)
    have ip : Integrable (fun t => 3.13 * X t + 50.2 * N t + 54.45 * H t) ν :=
      ia.add (ih.const_mul _)
    refine (integral_mono_ae iL (ip.mul_const (j ^ 2)) hL).trans ?_
    rw [integral_mul_const, integral_add ia (ih.const_mul _),
      integral_add (iX.const_mul _) (iN.const_mul _)]
    simp only [integral_const_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hX, hN, hh]) (sq_nonneg j)
  · have ip : Integrable (fun t => 9 * N t + 8.76 * H t) ν :=
      (iN.const_mul _).add (ih.const_mul _)
    refine (integral_mono_ae iM (ip.mul_const (j ^ 2)) hM).trans ?_
    rw [integral_mul_const, integral_add (iN.const_mul _) (ih.const_mul _)]
    simp only [integral_const_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hN, hh]) (sq_nonneg j)

end HarmonicMap
