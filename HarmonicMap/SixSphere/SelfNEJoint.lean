module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The joint completion of the shifted symmetric source

III.7B.3 and III.7D.3 of `main.tex`. The absolute value of the
mixed coefficient is at most 33.05 − 14r, even if it changes sign.
This allows the full interval for β + κ in (FI24).
-/

public section

namespace HarmonicMap

private theorem ne_joint_bound (b v J r α β γ : ℝ) (hJ : 0 ≤ J)
    (hr : 0 ≤ r) (hr' : r ≤ 0.507) (ha : -15.66 ≤ α) (hb : 14 ≤ β)
    (hb' : r * β + 14 * r ≤ 66.10) (hc : -0.45 ≤ γ) :
    0 ≤ J * ((21.64 + r * α) * b ^ 2 + (-33.05 + r * β) * b * v +
      (33.05 ^ 2 / (4 * 21.64) + r * γ) * v ^ 2) := by
  have h₁ : 0 < 21.64 - 15.66 * r := by linarith only [hr']
  have h₂ : 21.64 - 15.66 * r ≤ 21.64 + r * α := by
    linarith only [mul_le_mul_of_nonneg_left ha hr]
  have h₃ : (-33.05 + r * β) ^ 2 ≤ (33.05 - 14 * r) ^ 2 :=
    sq_le_sq' (by linarith only [mul_le_mul_of_nonneg_left hb hr]) (by linarith only [hb'])
  have h₄ : (33.05 - 14 * r) ^ 2 ≤
      4 * (21.64 - 15.66 * r) * (33.05 ^ 2 / (4 * 21.64) - 0.45 * r) := by
    rw [show (33.05 : ℝ) ^ 2 / (4 * 21.64) = 436921 / 34624 by norm_num]
    linarith only [hr, mul_nonneg hr (sub_nonneg.mpr hr')]
  have h₅ := mul_le_mul_of_nonneg_left hc hr
  refine mul_nonneg hJ ?_
  apply nonneg_of_mul_nonneg_right _ h₁
  linarith only [sq_nonneg (2 * (21.64 - 15.66 * r) * b + (-33.05 + r * β) * v),
    mul_le_mul_of_nonneg_right (h₃.trans h₄) (sq_nonneg v),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg h₁.le (sq_nonneg b)),
    mul_le_mul_of_nonneg_right h₅ (mul_nonneg h₁.le (sq_nonneg v))]

/-- The completion in (7B.2) absorbs the additional terms when the mixed entry is nonpositive. -/
theorem self_ne_joint (b v J r α β γ : ℝ) (hJ : 0 ≤ J) (hr : 0 ≤ r)
    (hr' : r ≤ 0.507) (ha : -15.66 ≤ α) (hb : 14 ≤ β) (hb' : r * β ≤ 33.05)
    (hc : -0.45 ≤ γ) :
    0 ≤ J * ((21.64 + r * α) * b ^ 2 + (-33.05 + r * β) * b * v +
      (33.05 ^ 2 / (4 * 21.64) + r * γ) * v ^ 2) :=
  ne_joint_bound b v J r α β γ hJ hr hr' ha hb (by linarith only [hb', hr']) hc

/-- The same completion for the actual weights in (FI24), with β denoting β + κ. -/
theorem self_ne_joint_range (b v J w k α β γ : ℝ) (hJ : 0 ≤ J)
    (hw : 0 ≤ w) (hw' : w ≤ 0.025) (hk : 6.77 ≤ k) (hk' : k ≤ 10.13)
    (ha : -15.66 ≤ α) (hb : 14 ≤ β) (hb' : β ≤ 87) (hc : -0.45 ≤ γ) :
    let r := 2 * w * k
    0 ≤ J * ((21.64 + r * α) * b ^ 2 + (-33.05 + r * β) * b * v +
      (33.05 ^ 2 / (4 * 21.64) + r * γ) * v ^ 2) := by
  intro r
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg zero_le_two hw) hk₀
  have hr' : r ≤ 0.507 := by
    unfold r
    linarith only [mul_le_mul hw' hk' hk₀ (by norm_num)]
  exact ne_joint_bound b v J r α β γ hJ hr hr' ha hb
    (by linarith only [mul_le_mul_of_nonneg_left hb' hr, hr']) hc

end HarmonicMap
