module

public import HarmonicMap.SixSphere.SelfREOperator
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Dependence of the rotation operator on the strong radius

III.3A.2, `main.tex` lines 11985–11994. Normalize the six coordinates
before applying the operator estimate. Each entry contains two
coordinate factors, giving the fourth power of the radius after squaring.
-/

open Finset

public section

namespace HarmonicMap

/-- The pointwise skew estimate with the full radius factor, including the poles. -/
theorem self_re_radius {δ a : Fin 6 → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hd : ∀ i k, (δ i - δ k) ^ 2 ≤ 14 * v) (y : Fin 6 → ℝ) :
    (∑ r, (∑ i, (δ r - δ i) * a r * a i * y i) ^ 2) ≤
      7 / 2 * v * (∑ i, a i ^ 2) ^ 2 * ∑ i, y i ^ 2 := by
  let s := ∑ i, a i ^ 2
  have hs : 0 ≤ s := sum_nonneg fun i _ => sq_nonneg (a i)
  rcases hs.eq_or_lt with hz | hp
  · have ha (i) : a i = 0 := by
      have h := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (a k))).mp hz.symm i (mem_univ i)
      exact sq_eq_zero_iff.mp h
    simp [ha]
  let b := fun i => a i / Real.sqrt s
  have hb : ∑ i, b i ^ 2 ≤ 1 := by
    simp only [b, div_pow, Real.sq_sqrt hs]
    simp only [div_eq_mul_inv, ← sum_mul]
    exact (mul_inv_cancel₀ hp.ne').le
  have ha (i) : a i = Real.sqrt s * b i :=
    (mul_div_cancel₀ (a i) (Real.sqrt_pos.mpr hp).ne').symm
  have he (r) : (∑ i, (δ r - δ i) * a r * a i * y i) =
      s * ∑ i, (δ r - δ i) * b r * b i * y i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ha r, ha i]
    calc
      _ = Real.sqrt s ^ 2 * ((δ r - δ i) * b r * b i * y i) := by ring
      _ = _ := by rw [Real.sq_sqrt hs]
  simp only [he, mul_pow, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (self_re_operator hv hd hb y) (sq_nonneg s)).trans_eq
    (by unfold s; ring)

end HarmonicMap
