module

public import HarmonicMap.SixSphere.SelfRadialCompare
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completing the odd meridional square

III.5D.2 of `main.tex`. For angular degree i, remove the ground state
with latitude profile z times the i-th power of the radius.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem differentiate (i : ℝ) {f : ℝ → E} {D : E} {t : ℝ}
    (ht : t ≠ 0) (hs : 0 < 1 - t ^ 2) (hd : HasDerivAt f ((1 - t ^ 2)⁻¹ • D) t) :
    HasDerivAt (fun z => (1 - z ^ 2) ^ 2 *
      (‖f z‖ ^ 2 / z - (i + 1) * z * ‖f z‖ ^ 2))
      ((1 - t ^ 2) * (‖D‖ ^ 2 +
        (i * (i + 4) - (i + 1) * (i + 6) * (1 - t ^ 2)) * ‖f t‖ ^ 2 -
        ‖D - (1 / t) • f t + ((i + 1) * t) • f t‖ ^ 2)) t := by
  have h₁ := ((hasDerivAt_pow 2 t).const_sub 1).pow 2
  have h₂ := hd.norm_sq
  have h₃ := hasDerivAt_id' t
  refine (h₁.mul ((h₂.fun_div h₃ ht).sub ((h₃.const_mul (i + 1)).mul h₂))).congr_deriv ?_
  rw [show D - (1 / t) • f t + ((i + 1) * t) • f t =
    D - (1 / t - (i + 1) * t) • f t by rw [sub_smul]; abel]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow |1 / t - (i + 1) * t|,
    sq_abs, real_inner_smul_right, real_inner_smul_right, real_inner_comm D (f t)]
  norm_num
  field_simp
  ring

/-- At degree two the constant subtracted from the round gradient is 24.
The difference quotient gives a continuous energy density at the equator. -/
theorem self_oc_ground (i : ℝ) {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let s := fun t : ℝ => 1 - t ^ 2
    let R := fun t => D t - dslope f 0 t + ((i + 1) * t) • f t
    let F := fun t => ‖D t‖ ^ 2 +
      (i * (i + 4) - (i + 1) * (i + 6) * s t) * ‖f t‖ ^ 2 - ‖R t‖ ^ 2
    ContinuousOn R (Icc (-1) 1) ∧ (∫ t in (-1 : ℝ)..1, s t * F t) = 0 := by
  intro s R F
  let ψ := fun z : ℝ => s z ^ 2 * (‖f z‖ ^ 2 / z - (i + 1) * z * ‖f z‖ ^ 2)
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cq : ContinuousOn (dslope f 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨hf, (hd 0 (by norm_num)).differentiableAt⟩
  have hq (t : ℝ) (ht : t ≠ 0) : dslope f 0 t = (1 / t) • f t := by
    rw [dslope_of_ne f ht, slope_def_module, h₀, sub_zero, sub_zero, one_div]
  have cw : ContinuousOn (fun t : ℝ => (i + 1) * t) (Icc (-1) 1) :=
    continuousOn_const.mul continuousOn_id
  have hc : ContinuousOn ψ (Icc (-1) 1) := by
    refine ((cs.pow 2).mul ((hf.inner (𝕜 := ℝ) cq).sub (cw.mul (hf.norm.pow 2)))).congr ?_
    intro t _
    change ψ t = s t ^ 2 * (⟪f t, dslope f 0 t⟫ - (i + 1) * t * ‖f t‖ ^ 2)
    unfold ψ
    by_cases ht : t = 0
    · simp [ht, h₀]
    rw [hq t ht, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have cR : ContinuousOn R (Icc (-1) 1) := (hD.sub cq).add (cw.smul hf)
  refine ⟨cR, ?_⟩
  have cF : ContinuousOn (fun t => s t * F t) (Icc (-1) 1) :=
    cs.mul (((hD.norm.pow 2).add ((continuousOn_const.sub
      (continuousOn_const.mul cs)).mul (hf.norm.pow 2))).sub (cR.norm.pow 2))
  have hF (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) (hne : t ≠ 0) :
      HasDerivAt ψ (s t * F t) t := by
    unfold F R
    rw [hq t hne]
    exact differentiate i hne
      (by linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]) (hd t ht)
  have he : ψ 1 - ψ (-1) = 0 := by norm_num [ψ, s]
  have hlo := self_radial_compare (G := fun _ => 0) hc cF
    (fun t ht hn => by simpa only [sub_zero] using hF t ht hn) (fun _ => le_rfl)
  have chi : ContinuousOn (fun t => -(s t * F t)) (Icc (-1) 1) := cF.neg
  have hhi := self_radial_compare (G := fun _ => 0) hc.neg chi
    (fun t ht hn => by simpa only [sub_zero] using (hF t ht hn).neg) (fun _ => le_rfl)
  rw [he] at hlo
  rw [Pi.neg_apply, Pi.neg_apply, intervalIntegral.integral_neg] at hhi
  linarith only [hlo, hhi, he]

end HarmonicMap
