module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Corner bounds for the signed coefficients in (FI13)

III.7B.4 of `main.tex`. For a fixed multiplier the two endpoints
bound each product in one of the two possible orders. Passing to
reciprocals reverses the endpoints of a positive denominator interval.
-/

public section

namespace HarmonicMap

private theorem nf_edge {x y a b l u : ℝ} (hx : x ∈ Set.Icc a b)
    (ha : a * y ∈ Set.Icc l u) (hb : b * y ∈ Set.Icc l u) :
    x * y ∈ Set.Icc l u := by
  rcases le_total 0 y with hy | hy
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 hy),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 hy),
      (mul_le_mul_of_nonpos_right hx.1 hy).trans ha.2⟩

/-- The four endpoint products control all products of two signed intervals. -/
theorem self_nf_product {x y a b c d l u : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d)
    (h : (a * c ∈ Set.Icc l u) ∧ (a * d ∈ Set.Icc l u) ∧
      (b * c ∈ Set.Icc l u) ∧ (b * d ∈ Set.Icc l u)) :
    x * y ∈ Set.Icc l u := by
  rw [mul_comm]
  apply nf_edge hy
  · rw [mul_comm]
    exact nf_edge hx h.1 h.2.2.1
  · rw [mul_comm]
    exact nf_edge hx h.2.1 h.2.2.2

/-- The four endpoint quotients suffice when the denominator interval is positive. -/
theorem self_nf_div {x y a b c d l u : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d)
    (hc : 0 < c) (h : (a / (2 * c) ∈ Set.Icc l u) ∧ (a / (2 * d) ∈ Set.Icc l u) ∧
      (b / (2 * c) ∈ Set.Icc l u) ∧ (b / (2 * d) ∈ Set.Icc l u)) :
    x / (2 * y) ∈ Set.Icc l u := by
  have hi : (2 * y)⁻¹ ∈ Set.Icc ((2 * d)⁻¹) ((2 * c)⁻¹) :=
    ⟨inv_anti₀ (mul_pos zero_lt_two (hc.trans_le hy.1))
        (mul_le_mul_of_nonneg_left hy.2 zero_le_two),
      inv_anti₀ (mul_pos zero_lt_two hc) (mul_le_mul_of_nonneg_left hy.1 zero_le_two)⟩
  simp only [div_eq_mul_inv] at h ⊢
  exact self_nf_product hx hi ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end HarmonicMap
