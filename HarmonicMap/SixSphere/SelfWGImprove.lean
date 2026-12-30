module

public import HarmonicMap.SixSphere.SelfWGInverse
public import HarmonicMap.SixSphere.SelfWGCorners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging the strong first harmonic

III.4G.3 of `main.tex`. Clear the inverse weights in (FI27) before comparing the two costs.
No division by the size of the operator is needed, even at zero.
-/

public section

namespace HarmonicMap

private theorem wg_inverse_clear (B D Z H T : ℝ) (hz : 0 < Z) (ht : 0 ≤ T)
    (hb : B ≤ D ^ 2 / Z + H / 9.82) (hd : D ^ 2 ≤ B * T) :
    (Z - T) * (9.82 * D ^ 2) ≤ Z * T * H := by
  have h := (le_div_iff₀ hz).mp (sub_le_iff_le_add.mpr hb)
  have k : (9.82 * B - H) * Z ≤ 9.82 * D ^ 2 := by
    have he : H / 9.82 = H * 50 / 491 := by ring
    rw [he] at h
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_right hd hz.le, mul_le_mul_of_nonneg_right k ht]

/-- Cleared form of the inverse comparison, allowing a zero pairing norm Q. -/
theorem self_wg_inverse_clear (y L Q Z H : ℝ)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hl : 0 ≤ L) (hl' : L ≤ 1)
    (hz : 0 < Z) (hh : 0 ≤ H)
    (h : (3.55 / 0.60) * (Z - 1) + 0.444 + 1.6872 * y + 0.7104 * L ≤ H)
    (hq : Q ^ 2 / 4 ≤ 9.82 * (1 - 0.429 * y + 0.277 * L) ^ 2) :
    let T := 1.007 - 0.35 * y + 0.085 * L
    (Z - T) * Q ^ 2 ≤ 4 * Z * T * H := by
  intro T
  have ht : 0 ≤ T := by unfold T; linarith only [hy', hl]
  have hb := (self_wg_inverse y L Z hy hl hz).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 9.82)))
  have hk := wg_inverse_clear _ _ _ _ T hz ht hb (self_wg_corners y L hy hy' hl hl')
  rcases le_total Z T with h₁ | h₁
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (sq_nonneg Q)).trans (by positivity)
  linarith only [hk, mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h₁)]

/-- Transfer a bound on a squared operator value X to the smaller strong charge. -/
theorem self_wg_improve (Q Z H T X N C : ℝ) (hz : 0 < Z) (ht : 0 ≤ T)
    (hh : 0 ≤ H) (hn : 0 ≤ N) (hc : 0 ≤ C)
    (h : (Z - T) * Q ^ 2 ≤ 4 * Z * T * H)
    (hx : X ≤ Q ^ 2 * N) (hk : X ≤ 4 * Z * C) :
    X ≤ 4 * T * (C + H * N) := by
  rcases le_total Z T with h₁ | h₁
  · linarith only [hk, mul_le_mul_of_nonneg_right h₁ hc, show 0 ≤ T * H * N by positivity]
  apply le_of_mul_le_mul_left _ hz
  linarith only [mul_le_mul_of_nonneg_right h hn, mul_le_mul_of_nonneg_right hk ht,
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h₁)]

end HarmonicMap
