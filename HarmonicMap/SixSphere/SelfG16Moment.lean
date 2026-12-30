module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial moment and displacement from the first six axes

III.1.24, `main.tex` lines 9898–9944. The first six singular values
give the radial moment M. Bound its square by substituting the variance
and the displacement bound before taking a square root.
-/

open Finset

public section

namespace HarmonicMap

/-- The numerical interval for the reference moment in (G16) and (SM). -/
theorem self_radial_reference_bounds :
    0.92038 < 75 * Real.pi / 256 ∧ 75 * Real.pi / 256 < 0.9204 := by
  constructor <;> linarith only [Real.pi_gt_d6, Real.pi_lt_d6]

/-- The trace of the first six squared singular values splits into mean and variance. -/
theorem self_g_sixteen_moment_sq {s : ℝ} {x α : Fin 7 → ℝ}
    (hsum : ∑ i, x i = 7) (hx : ∀ i, α i ^ 2 = s * x i) :
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let V := (∑ i : Fin 6, (α i.castSucc - m) ^ 2) / 7
    let M := (∑ i : Fin 6, α i.castSucc) / 7
    M ^ 2 = 6 / 7 * (s - s * x (Fin.last 6) / 7 - V) := by
  intro m V M
  rw [Fin.sum_univ_castSucc] at hsum
  have h : (∑ i : Fin 6, α i.castSucc ^ 2) = s * (7 - x (Fin.last 6)) := by
    simp_rw [hx]
    rw [← mul_sum, eq_sub_of_add_eq hsum]
  unfold V
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, h, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold m M
  ring

/-- **(G16), second inequality.** Use the radial moment and (VS) to bound ε. -/
theorem self_g_sixteen_epsilon {s v ℓ M V : ℝ} (hs : 0 < s) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv : v ≤ 0.059) (hw : (1 - s) / s + 0.29 * v + 0.060 * ℓ < 0.044)
    (hV : V ≤ 0.29 * s * v) (hM : 0 ≤ M) (hm : M ^ 2 = 6 / 7 * (s - s * ℓ / 7 - V)) :
    75 * Real.pi / 256 - M < 0.01465 + 0.040 * ℓ := by
  let A := 0.90575 - 0.040 * ℓ
  have hA : A ^ 2 ≤ 6 / 7 := by
    unfold A
    linarith only [hl, mul_nonneg hl (sub_nonneg.mpr hl')]
  have hchord : A ^ 2 * (1.044 - 0.29 * 0.059 - 0.060 * ℓ) <
      6 / 7 * (1 - ℓ / 7 - 0.29 * 0.059) := by
    unfold A
    linarith only [hl, mul_nonneg hl (sub_nonneg.mpr hl'), pow_nonneg hl 3]
  have hbound : A ^ 2 * (1.044 - 0.29 * v - 0.060 * ℓ) <
      6 / 7 * (1 - ℓ / 7 - 0.29 * v) := by
    linarith only [hchord, mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hv)]
  have hmass : 1 < s * (1.044 - 0.29 * v - 0.060 * ℓ) := by
    rw [← lt_sub_iff_add_lt, ← lt_sub_iff_add_lt, div_lt_iff₀ hs] at hw
    linarith only [hw]
  have hsquare : A ^ 2 < M ^ 2 := by
    linarith only [mul_lt_mul_of_pos_left hbound hs, mul_le_mul_of_nonneg_left hmass.le
      (sq_nonneg A), hm, hV]
  have hlt : A < M := lt_of_not_ge fun h =>
    (not_le.mpr hsquare) (pow_le_pow_left₀ hM h 2)
  unfold A at hlt
  linarith only [hlt, self_radial_reference_bounds.2]

end HarmonicMap
