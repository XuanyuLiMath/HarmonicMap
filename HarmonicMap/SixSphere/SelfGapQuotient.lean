module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two even quotients of an odd radial profile

III.2D.1, `main.tex` lines 11587–11620. Extend the divided difference
by the derivative at zero. The factors of squared height in (2D.2)
and (Ax) then cancel the apparent singularities in both energies.
-/

open Set

public section

namespace HarmonicMap

/-- The divided difference at zero is the weighted derivative there. -/
theorem self_gap_quotient_zero {f D : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    dslope f 0 0 = D 0 := by
  rw [dslope_same, (hd 0 (by norm_num)).deriv]
  norm_num

private theorem gap_quotient_continuous {f D : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    ContinuousOn (dslope f 0) (Icc (-1) 1) :=
  (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
    ⟨hf, (hd 0 (by norm_num)).differentiableAt⟩

/-- Division by height and by height over radius gives even continuous profiles
with the stated derivatives away from the equator and poles. -/
theorem self_gap_quotient {f D : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (_hD : ContinuousOn D (Icc (-1) 1)) (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let q := dslope f 0
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let Q := fun t => (D t - s t * q t) / t
    let R := fun t => r t * (D t - q t) / t
    ContinuousOn q (Icc (-1) 1) ∧ ContinuousOn (fun t => r t * q t) (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, q (-t) = q t) ∧
      (∀ t ∈ Icc (-1) 1, r (-t) * q (-t) = r t * q t) ∧
      ∀ t ∈ Ioo (-1) 1, t ≠ 0 →
        HasDerivAt q (Q t / s t) t ∧ HasDerivAt (fun z => r z * q z) (R t / s t) t := by
  intro q s r Q R
  have cq := gap_quotient_continuous hf hd
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have hf₀ : f 0 = 0 := by
    have h := he 0 (by norm_num)
    rw [neg_zero] at h
    linarith only [h]
  have hq (t : ℝ) (ht : t ≠ 0) : q t = f t / t := by
    unfold q
    rw [dslope_of_ne f ht, slope_def_field, hf₀, sub_zero, sub_zero]
  have hpar (t : ℝ) (ht : t ∈ Icc (-1) 1) : q (-t) = q t := by
    by_cases h : t = 0
    · rw [h, neg_zero]
    rw [hq _ (neg_ne_zero.mpr h), hq t h, he t ht, neg_div_neg_eq]
  refine ⟨cq, cs.sqrt.mul cq, hpar, ?_, ?_⟩
  · intro t ht
    rw [hpar t ht]
    simp only [r, s, neg_sq]
  intro t ht hn
  have hs : 0 < s t := by unfold s; nlinarith [ht.1, ht.2]
  have dq : HasDerivAt q (Q t / s t) t := by
    have h : q =ᶠ[nhds t] (fun z => f z / z) := by
      filter_upwards [isOpen_ne.mem_nhds hn] with z hz
      exact hq z hz
    have df : HasDerivAt f (D t / s t) t := hd t ht
    refine ((df.fun_div (hasDerivAt_id' t) hn).congr_of_eventuallyEq h).congr_deriv ?_
    unfold Q
    rw [hq t hn]
    field_simp
  have dr : HasDerivAt r (-t / r t) t := by
    have ds : HasDerivAt s (-(2 * t)) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_sub 1
    refine (ds.sqrt hs.ne').congr_deriv ?_
    unfold r
    ring
  have hr : r t ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hr₂ : r t ^ 2 = s t := Real.sq_sqrt hs.le
  have hr' : -t / r t = -t * r t / s t := by
    rw [← hr₂, sq, mul_div_mul_right _ _ hr]
  refine ⟨dq, (dr.mul dq).congr_deriv ?_⟩
  rw [hr']
  unfold Q R
  field_simp
  unfold s
  ring

/-- The two weighted derivative energies agree with continuous expressions
on the entire closed interval, including height zero. -/
theorem self_gap_quotient_energy (n : ℕ) {f D : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let q := dslope f 0
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let Q := fun t => (D t - s t * q t) / t
    let R := fun t => r t * (D t - q t) / t
    ContinuousOn (fun t => t ^ 2 * s t ^ n * Q t ^ 2) (Icc (-1) 1) ∧
      ContinuousOn (fun t => t ^ 2 * s t ^ n * R t ^ 2) (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, t ^ 2 * s t ^ n * Q t ^ 2 = s t ^ n * (D t - s t * q t) ^ 2) ∧
      ∀ t ∈ Icc (-1) 1, t ^ 2 * s t ^ n * R t ^ 2 = s t ^ (n + 1) * (D t - q t) ^ 2 := by
  intro q s r Q R
  have cq : ContinuousOn q (Icc (-1) 1) := gap_quotient_continuous hf hd
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have hq₀ : q 0 = D 0 := self_gap_quotient_zero hd
  have hQ (t : ℝ) : t * Q t = D t - s t * q t := by
    by_cases h : t = 0
    · simp [h, hq₀, s]
    unfold Q
    rw [mul_comm, div_mul_cancel₀ _ h]
  have hR (t : ℝ) : t * R t = r t * (D t - q t) := by
    by_cases h : t = 0
    · simp [h, hq₀]
    unfold R
    rw [mul_comm, div_mul_cancel₀ _ h]
  have eQ (t : ℝ) (_ : t ∈ Icc (-1) 1) :
      t ^ 2 * s t ^ n * Q t ^ 2 = s t ^ n * (D t - s t * q t) ^ 2 := by
    rw [mul_comm (t ^ 2), mul_assoc, ← mul_pow, hQ]
  have eR (t : ℝ) (ht : t ∈ Icc (-1) 1) :
      t ^ 2 * s t ^ n * R t ^ 2 = s t ^ (n + 1) * (D t - q t) ^ 2 := by
    have hs : 0 ≤ s t := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
    have hr : r t ^ 2 = s t := Real.sq_sqrt hs
    rw [mul_comm (t ^ 2), mul_assoc, ← mul_pow, hR, mul_pow, hr,
      pow_succ (s t) n, mul_assoc]
  exact ⟨((cs.pow n).mul ((hD.sub (cs.mul cq)).pow 2)).congr eQ,
    ((cs.pow (n + 1)).mul ((hD.sub cq).pow 2)).congr eR, eQ, eR⟩

end HarmonicMap
