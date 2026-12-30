module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import HarmonicMap.SixSphere.SelfRadialCompare
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unrestricted radial gap

III.2D.1, `main.tex` lines 11526–11566. For the height weight
`(1 - t²)ⁿ`, complete a square on either side of the equator and
then use the minimizing property of the weighted mean.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

private theorem gap_center_derivative (n : ℕ) {f : ℝ → ℝ} {t d : ℝ} (ht : t ≠ 0)
    (hs : 0 < 1 - t ^ 2) (hd : HasDerivAt f (d / (1 - t ^ 2)) t) :
    HasDerivAt (fun z => (1 - z ^ 2) ^ (n + 1) * (f z - f 0) ^ 2 / z)
      ((1 - t ^ 2) ^ n * d ^ 2 - (2 * (n : ℝ) + 1) * (1 - t ^ 2) ^ n * (f t - f 0) ^ 2 -
        (1 - t ^ 2) ^ n * (d - (f t - f 0) / t) ^ 2) t := by
  have h₁ := ((hasDerivAt_pow 2 t).const_sub 1).pow (n + 1)
  have h₂ := (hd.sub_const (f 0)).pow 2
  refine ((h₁.mul h₂).fun_div (hasDerivAt_id' t) ht).congr_deriv ?_
  norm_num
  rw [pow_succ (1 - t ^ 2) n]
  field_simp
  ring

/-- The gap `2n + 1` holds with the equatorial value as center. -/
theorem self_gap_center (n : ℕ) {f D : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    (∫ t in (-1 : ℝ)..1, (2 * (n : ℝ) + 1) * (1 - t ^ 2) ^ n * (f t - f 0) ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * D t ^ 2 := by
  let ψ := fun t : ℝ => (1 - t ^ 2) ^ (n + 1) * (f t - f 0) ^ 2 / t
  let G := fun t : ℝ => |1 - t ^ 2| ^ n * (D t - (f t - f 0) / t) ^ 2
  have cs : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Icc (-1) 1) :=
    continuousOn_const.sub (continuousOn_id.pow 2)
  have cg : ContinuousOn (fun t => f t - f 0) (Icc (-1) 1) := hf.sub continuousOn_const
  have cq : ContinuousOn (dslope f 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨hf, (hd 0 (by norm_num)).differentiableAt⟩
  have hc : ContinuousOn ψ (Icc (-1) 1) := by
    refine (((cs.pow (n + 1)).mul cg).mul cq).congr fun t _ => ?_
    change ψ t = (1 - t ^ 2) ^ (n + 1) * (f t - f 0) * dslope f 0 t
    by_cases ht : t = 0
    · simp [ψ, ht]
    rw [dslope_of_ne f ht, slope_def_field, sub_zero]
    unfold ψ
    ring
  have cL : ContinuousOn (fun t => (2 * (n : ℝ) + 1) * (1 - t ^ 2) ^ n *
      (f t - f 0) ^ 2) (Icc (-1) 1) := (continuousOn_const.mul (cs.pow n)).mul (cg.pow 2)
  have cR : ContinuousOn (fun t => (1 - t ^ 2) ^ n * D t ^ 2) (Icc (-1) 1) :=
    (cs.pow n).mul (hD.pow 2)
  have cF : ContinuousOn (fun t => (1 - t ^ 2) ^ n * D t ^ 2 -
      (2 * (n : ℝ) + 1) * (1 - t ^ 2) ^ n * (f t - f 0) ^ 2) (Icc (-1) 1) :=
    cR.sub cL
  have hgap := self_radial_compare (G := G) hc cF (fun t ht hne => by
    have hs : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    unfold G
    rw [abs_of_pos hs]
    exact gap_center_derivative n hne hs (hd t ht))
    (fun t => mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _))
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable_of_Icc hab cR)
    (ContinuousOn.intervalIntegrable_of_Icc hab cL)] at hgap
  have hz : (0 : ℝ) = ψ 1 - ψ (-1) := by simp [ψ, pow_succ]
  exact sub_nonneg.mp (hz.le.trans hgap)

/-- The same radial gap about any constant satisfying the weighted mean equation. -/
theorem self_gap_general (n : ℕ) {f D : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    (M : ℝ) (hM : (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * (f t - M)) = 0) :
    (∫ t in (-1 : ℝ)..1, (2 * (n : ℝ) + 1) * (1 - t ^ 2) ^ n * (f t - M) ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * D t ^ 2 := by
  let L := 2 * (n : ℝ) + 1
  let w := fun t : ℝ => (1 - t ^ 2) ^ n
  let A := fun m t => L * w t * (f t - m) ^ 2
  let B := fun t => (2 * L * (M - f 0)) * (w t * (f t - M))
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have cw : ContinuousOn w (Icc (-1) 1) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).pow n
  have iA (m) : IntervalIntegrable (A m) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((continuousOn_const.mul cw).mul ((hf.sub continuousOn_const).pow 2))
  have iB : IntervalIntegrable B volume (-1) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_const.mul (cw.mul (hf.sub continuousOn_const)))
  have hz : (∫ t in (-1 : ℝ)..1, B t) = 0 := by
    unfold B w
    rw [intervalIntegral.integral_const_mul, hM, mul_zero]
  refine le_trans ?_ (self_gap_center n hf hD hd)
  have hle (t : ℝ) (ht : t ∈ Icc (-1) 1) : A M t + B t ≤ A (f 0) t := by
    have hs : 0 ≤ 1 - t ^ 2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]
    have hw : 0 ≤ w t := pow_nonneg hs n
    have hL : 0 ≤ L := by unfold L; positivity
    unfold A B
    linarith only [mul_nonneg (mul_nonneg hL hw) (sq_nonneg (M - f 0))]
  have h := intervalIntegral.integral_mono_on hab ((iA M).add iB) (iA (f 0)) hle
  rw [intervalIntegral.integral_add (iA M) iB, hz, add_zero] at h
  exact h

end HarmonicMap
