module

public import HarmonicMap.SixSphere.SelfEvenTenDiagonal
public import HarmonicMap.SixSphere.SelfEvenTenDeviation
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar cost on a trace-free strong diagonal

III.3C.4, `main.tex` lines 12655–12684. Use the weighted average of the
six deviations in the diagonal estimate. The largest squared deviation
controls the quadratic term and Cauchy–Schwarz controls the trace cost.
-/

open Finset

public section

namespace HarmonicMap

private theorem even_price_average {y M b : ℝ} (hm : 0 ≤ M) (hy : |y| ≤ b * M) :
    ∃ r, -b ≤ r ∧ r * M = y := by
  rcases hm.eq_or_lt with hz | hp
  · rw [← hz, mul_zero] at hy
    exact ⟨-b, le_rfl, by rw [← hz, mul_zero, abs_nonpos_iff.mp hy]⟩
  refine ⟨y / M, (le_div_iff₀ hp).mpr ?_, div_mul_cancel₀ _ hp.ne'⟩
  rw [neg_mul]
  exact (abs_le.mp hy).1

/-- The diagonal chord in (RE10), with the projection trace cost included. -/
theorem self_even_price_diag {m ℓ d q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hd : 38.18 ≤ d) (hd' : d ≤ 41.34)
    (hq : 49.47 ≤ q) (hq' : q ≤ 49.48) {δ f : Fin 6 → ℝ}
    (hδ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hf : ∑ i, f i = 0) :
    let K := 27.636 + 20.5 * m
    let w : ℝ := 4 / 143 - 2 / 63 + 16 / 847
    let h' : ℝ := 24 / 143 - 16 / 121
    let S := 7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2
    let A := 9.8563 + 12.293 * ((7 - ℓ) / 6) + 276 / (77 * 6) -
      (2 / 143 * S + h' * (d ^ 2 / 36)) / K
    let B := 12.293 + 72 / 11 - h' * d * q / (3 * K)
    let C := -h' * q ^ 2 / K
    (23.4 * (1 - m / 0.243) + 13.08 * (m / 0.243)) * (∑ i, f i ^ 2) ≤
      (∑ i, (A + B * δ i + C * δ i ^ 2) * f i ^ 2) -
        w * q ^ 2 * (∑ i, δ i * f i) ^ 2 / K := by
  intro K w h' S A B C
  let M := ∑ i, f i ^ 2
  have hm₀ : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨r, hr, hy⟩ := even_price_average hm₀ (self_even_ten_deviation hm hδ h₂ hf).1
  rw [← neg_mul] at hr
  have hbound : 23.4 * (1 - m / 0.243) + 13.08 * (m / 0.243) ≤
      A + B * r + C * (35 * m ^ 2 / 6) - w * q ^ 2 * (7 * m ^ 2) / K := by
    refine (self_even_ten_diagonal hm hm' hl hl' hd hd' hq hq' hr).trans_eq ?_
    unfold A B C S
    rw [div_mul_eq_div_div (h' * d * q) 3 K]
    unfold K w h'
    ring
  have hK : 0 < K := by unfold K; positivity
  have hw : 0 ≤ w := by unfold w; norm_num
  have hC : C ≤ 0 := by
    have hh : 0 ≤ h' := by unfold h'; norm_num
    unfold C
    rw [neg_mul, neg_div]
    exact neg_nonpos.mpr (by positivity)
  have hu : (∑ i, δ i ^ 2 * f i ^ 2) ≤ 35 * m ^ 2 / 6 * M := by
    unfold M
    rw [mul_sum]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ((self_g_eight_moments hδ h₂).2.2 i) (sq_nonneg _)
  have ht := sum_mul_sq_le_sq_mul_sq univ δ f
  rw [h₂] at ht
  have he : (∑ i, (A + B * δ i + C * δ i ^ 2) * f i ^ 2) =
      A * M + B * (r * M) + C * ∑ i, δ i ^ 2 * f i ^ 2 := by
    rw [hy]
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, M]
  rw [he]
  refine (mul_le_mul_of_nonneg_right hbound hm₀).trans ?_
  rw [sub_mul, add_mul, add_mul, mul_assoc B, mul_assoc C,
    show w * q ^ 2 * (7 * m ^ 2) / K * M = w * q ^ 2 * (7 * m ^ 2 * M) / K by ring]
  exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonpos_left hu hC))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) hK.le)

end HarmonicMap
