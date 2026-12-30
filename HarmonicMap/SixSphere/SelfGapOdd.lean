module

public import HarmonicMap.SixSphere.SelfRadialCompare
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two exact radial decompositions at the equator

III.2D.1, `main.tex` lines 11587–11620, (2D.1) and (Ax). For either
division, vanishing at zero suffices. The continuous extension of the
quotient agrees almost everywhere with ordinary division.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

private theorem odd_integral (m n : ℕ) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd₀ : DifferentiableAt ℝ f 0) (R : ℝ → ℝ → ℝ)
    (hR : ∀ q : ℝ → ℝ, ContinuousOn q (Icc (-1) 1) →
      ContinuousOn (fun t => R t (q t)) (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 →
      HasDerivAt (fun z => (1 - z ^ 2) ^ (m + 1) * f z ^ 2 / z)
        ((1 - t ^ 2) ^ n * D t ^ 2 - (1 - t ^ 2) ^ n * R t (f t / t)) t) :
    (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * D t ^ 2) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * R t (f t / t) := by
  let ψ := fun z : ℝ => (1 - z ^ 2) ^ (m + 1) * f z ^ 2 / z
  let L := fun t : ℝ => (1 - t ^ 2) ^ n * D t ^ 2
  let V := fun t : ℝ => (1 - t ^ 2) ^ n * R t (dslope f 0 t)
  have cs : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Icc (-1) 1) :=
    continuousOn_const.sub (continuousOn_id.pow 2)
  have cq : ContinuousOn (dslope f 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2 ⟨hf, hd₀⟩
  have hq (t : ℝ) (ht : t ≠ 0) : dslope f 0 t = f t / t := by
    rw [dslope_of_ne f ht, slope_def_field, h₀, sub_zero, sub_zero]
  have hc : ContinuousOn ψ (Icc (-1) 1) := by
    refine (((cs.pow (m + 1)).mul hf).mul cq).congr fun t _ => ?_
    change ψ t = (1 - t ^ 2) ^ (m + 1) * f t * dslope f 0 t
    by_cases ht : t = 0
    · simp [ψ, ht, h₀]
    rw [hq t ht]
    unfold ψ
    ring
  have cL : ContinuousOn L (Icc (-1) 1) := (cs.pow n).mul (hD.pow 2)
  have cV : ContinuousOn V (Icc (-1) 1) := (cs.pow n).mul (hR _ cq)
  have cF : ContinuousOn (fun t => L t - V t) (Icc (-1) 1) := cL.sub cV
  have hF (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) (hne : t ≠ 0) :
      HasDerivAt ψ (L t - V t) t := by
    unfold V
    rw [hq t hne]
    exact hd t ht hne
  have he : ψ 1 - ψ (-1) = 0 := by simp [ψ, pow_succ]
  have hz : (∫ t in (-1 : ℝ)..1, L t - V t) = 0 := by
    have hlo := self_radial_compare (G := fun _ => 0) hc cF
      (fun t ht hn => by simpa only [sub_zero] using hF t ht hn) (fun _ => le_rfl)
    have chi : ContinuousOn (fun t => -(L t - V t)) (Icc (-1) 1) := cF.neg
    have hhi := self_radial_compare (G := fun _ => 0) hc.neg chi
      (fun t ht hn => by simpa only [sub_zero] using (hF t ht hn).neg) (fun _ => le_rfl)
    rw [he] at hlo
    rw [Pi.neg_apply, Pi.neg_apply, intervalIntegral.integral_neg] at hhi
    linarith only [hlo, hhi, he]
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_sub (cL.intervalIntegrable_of_Icc hab)
    (cV.intervalIntegrable_of_Icc hab), sub_eq_zero] at hz
  refine hz.trans (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht _
  unfold V
  rw [hq t ht]

/-- The first division in (2D.1), with remainder `D - f/t`. -/
theorem self_gap_odd_first (n : ℕ) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * D t ^ 2) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n *
        ((2 * (n : ℝ) + 1) * f t ^ 2 + (D t - f t / t) ^ 2) := by
  refine odd_integral n n hf hD h₀ (hd 0 (by norm_num)).differentiableAt
    (fun t q => (2 * (n : ℝ) + 1) * f t ^ 2 + (D t - q) ^ 2)
    (fun _ cq => (continuousOn_const.mul (hf.pow 2)).add ((hD.sub cq).pow 2)) ?_
  intro t ht hne
  have hs : 0 < 1 - t ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  have h₁ := ((hasDerivAt_pow 2 t).const_sub 1).pow (n + 1)
  refine ((h₁.mul ((hd t ht).pow 2)).fun_div (hasDerivAt_id' t) hne).congr_deriv ?_
  norm_num
  rw [pow_succ (1 - t ^ 2) n]
  field_simp
  ring

/-- The division by height in (Ax), with remainder `D - (1-t²)f/t`. -/
theorem self_gap_odd_second (n : ℕ) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * D t ^ 2) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n *
        ((2 * (n : ℝ) + 4) * (1 - t ^ 2) * f t ^ 2 +
          (D t - (1 - t ^ 2) * (f t / t)) ^ 2) := by
  have cs : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Icc (-1) 1) :=
    continuousOn_const.sub (continuousOn_id.pow 2)
  refine odd_integral (n + 1) n hf hD h₀ (hd 0 (by norm_num)).differentiableAt
    (fun t q => (2 * (n : ℝ) + 4) * (1 - t ^ 2) * f t ^ 2 + (D t - (1 - t ^ 2) * q) ^ 2)
    (fun _ cq => ((continuousOn_const.mul cs).mul (hf.pow 2)).add
      ((hD.sub (cs.mul cq)).pow 2)) ?_
  intro t ht hne
  have hs : 0 < 1 - t ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  have h₁ := ((hasDerivAt_pow 2 t).const_sub 1).pow (n + 1 + 1)
  refine ((h₁.mul ((hd t ht).pow 2)).fun_div (hasDerivAt_id' t) hne).congr_deriv ?_
  norm_num
  rw [pow_succ (1 - t ^ 2) (n + 1), pow_succ (1 - t ^ 2) n]
  field_simp
  ring

end HarmonicMap
