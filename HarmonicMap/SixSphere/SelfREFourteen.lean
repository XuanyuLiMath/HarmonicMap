module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing from the singular-value variance to the spread

III.3A.3, `main.tex` lines 12093–12139. For the lower bound, keep
the increase of the leading square above the lower endpoint to pay
for the increase of the error. For the upper bound, estimate both
terms at the upper endpoint and square the proposed correction.
-/

public section

namespace HarmonicMap

private theorem re_fourteen_lo {A p n ℓ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hn : 0.11998 * p ^ 2 ≤ n) (hn' : n ≤ 0.1255 * p ^ 2)
    (ha : 0 ≤ A) (ha₂ : A ^ 2 = n * (2 / 21 * (7 - ℓ - n))) :
    (0.2827 - 0.0339 * p - 0.0026 * p ^ 2 - 0.0206 * ℓ) * p ≤
      A - n * Real.sqrt (5 / 63) := by
  let u := 0.0206 * ℓ + 0.0026 * p ^ 2
  let b := 0.2827 - u
  let d := n - 0.11998 * p ^ 2
  let g := 2 / 21 * (7 - ℓ - n)
  have hp₂ : p ^ 2 ≤ 1 := by nlinarith only [hp, hp']
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 0.00466 := by unfold u; linarith only [hl', hp₂]
  have hd : 0 ≤ d := sub_nonneg.mpr hn
  have hn₀ : 0 ≤ n := le_trans (by positivity) hn
  have hg : 0.6 ≤ g := by unfold g; linarith only [hl', hn', hp₂]
  have hb₂ : b ^ 2 ≤ 0.11998 * g := by
    have h := mul_nonneg hu (sub_nonneg.mpr hu')
    unfold b g u
    unfold u at h
    linarith only [h, hl, hn', sq_nonneg p]
  have hb : b * p ≤ 0.2827 := by
    unfold b
    linarith only [mul_nonneg hu hp, hp']
  have hd' : d ≤ 0.1255 := by unfold d; linarith only [hn', hp₂, sq_nonneg p]
  have hmain : b * p + 0.282 * d ≤ A := by
    refine le_of_sq_le_sq ?_ ha
    have he : A ^ 2 = 0.11998 * g * p ^ 2 + g * d := by
      change A ^ 2 = n * g at ha₂
      rw [ha₂]
      unfold d
      ring
    linarith only [he, mul_le_mul_of_nonneg_right hb₂ (sq_nonneg p),
      mul_le_mul_of_nonneg_right hb hd, mul_le_mul_of_nonneg_right hd' hd,
      mul_le_mul_of_nonneg_right hg hd, hd]
  have hr : Real.sqrt (5 / 63) ≤ 0.282 := by
    rw [Real.sqrt_le_iff]
    norm_num
  unfold b u d at hmain
  linarith only [hmain, mul_le_mul_of_nonneg_left hr hn₀, sq_nonneg p]

private theorem re_fourteen_hi {A p n ℓ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 ≤ ℓ)
    (hn : 0 ≤ n) (hn' : n ≤ 0.1255 * p ^ 2)
    (ha₂ : A ^ 2 = n * (2 / 21 * (7 - ℓ - n))) :
    A + n * Real.sqrt (5 / 63) ≤ (0.290 + 0.0344 * p) * p := by
  let m := 0.1255 * p ^ 2
  have hp₂ : p ^ 2 ≤ 1 := by nlinarith only [hp, hp']
  have hm : m ≤ 0.1255 := by unfold m; linarith only [hp₂]
  have h : A ^ 2 ≤ m * (2 / 21 * (7 - m)) := by
    have hmn : n ≤ m := hn'
    linarith only [ha₂, mul_nonneg hn hl, mul_nonneg (sub_nonneg.mpr hmn)
      (show 0 ≤ 7 - m - n by linarith only [hm, hmn])]
  have hA : A ≤ (0.28926 - 0.00259 * p ^ 2) * p := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith only [hp₂]) hp)
    unfold m at h
    linarith only [h, sq_nonneg p, sq_nonneg (p ^ 2), sq_nonneg (p ^ 3)]
  have hr : Real.sqrt (5 / 63) ≤ 0.28175 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hr' : n * Real.sqrt (5 / 63) ≤ 0.03536 * p ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hr hn, hn', sq_nonneg p]
  have hq : 0.28926 + 0.03536 * p - 0.00259 * p ^ 2 ≤ 0.290 + 0.0344 * p := by
    linarith only [sq_nonneg (p - 0.2), hp, sq_nonneg p]
  linarith only [hA, hr', mul_le_mul_of_nonneg_right hq hp]

/-- **(RE14)** for the two-sided spread estimate. -/
theorem self_re_fourteen {p n v ℓ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hn : 0.11998 * p ^ 2 ≤ n) (hn' : n ≤ 0.1255 * p ^ 2)
    (h : let A := Real.sqrt (n / 7) * (2 * Real.sqrt ((7 - ℓ) / 6 - n / 6))
         let B := n * Real.sqrt (5 / 63)
         A - B ≤ Real.sqrt v ∧ Real.sqrt v ≤ A + B) :
    (0.2827 - 0.0339 * p - 0.0026 * p ^ 2 - 0.0206 * ℓ) * p ≤ Real.sqrt v ∧
      Real.sqrt v ≤ (0.290 + 0.0344 * p) * p := by
  let A := Real.sqrt (n / 7) * (2 * Real.sqrt ((7 - ℓ) / 6 - n / 6))
  have hn₀ : 0 ≤ n := le_trans (by positivity) hn
  have hA : A ^ 2 = n * (2 / 21 * (7 - ℓ - n)) := by
    have hp₂ : p ^ 2 ≤ 1 := by nlinarith only [hp, hp']
    have ht : 0 ≤ (7 - ℓ) / 6 - n / 6 := by linarith only [hl', hn', hp₂]
    unfold A
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ n / 7), Real.sq_sqrt ht]
    ring
  exact ⟨(re_fourteen_lo hp hp' hl hl' hn hn' (by unfold A; positivity) hA).trans h.1,
    h.2.trans (re_fourteen_hi hp hp' hl hn₀ hn' hA)⟩

end HarmonicMap
