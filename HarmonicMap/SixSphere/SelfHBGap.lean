module

public import HarmonicMap.SixSphere.SelfRadialCompare
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.NormNum.OfScientific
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
# Division by height on Hilbert-valued angular profiles

III.2D.1 and III.5D.1 of `main.tex`. Complete the meridional
square with its quadratic coefficient before integrating.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hb_gap_derivative (B : ℝ) {f : ℝ → E} {D : E} {t : ℝ}
    (ht : t ≠ 0) (hs : 0 < 1 - t ^ 2) (hd : HasDerivAt f ((1 - t ^ 2)⁻¹ • D) t) :
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => B + 1.14 * s t
    HasDerivAt (fun z => s z ^ 3 * W z * (‖f z‖ ^ 2 / z))
      (s t ^ 2 * (W t * ‖D‖ ^ 2 - (5 * B + 7 * 1.14 * s t) * ‖f t‖ ^ 2 -
        W t * ‖D - (1 / t) • f t‖ ^ 2)) t := by
  intro s W
  have h := (hasDerivAt_pow 2 t).const_sub 1
  have h₁ := (h.pow 3).mul ((h.const_mul 1.14).const_add B)
  refine (h₁.mul (hd.norm_sq.fun_div (hasDerivAt_id' t) ht)).congr_deriv ?_
  unfold W s
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow |1 / t|, sq_abs,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm D (f t)]
  norm_num
  field_simp
  ring

/-- The exact identity (2D.1) under the signed height law. It suffices that the
profile vanishes at the equator. -/
theorem self_hb_gap (a : 𝔼) (ha : ‖a‖ = 1) (B : ℝ) {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => B + 1.14 * s t
    let Q := fun t => W t * ‖D t‖ ^ 2
    let G := fun t => (5 * B + 7 * 1.14 * s t) * ‖f t‖ ^ 2
    let R := fun t => W t * ‖D t - (1 / t) • f t‖ ^ 2
    Integrable Q ν ∧ Integrable G ν ∧ Integrable R ν ∧
      (∫ t, Q t ∂ν) = (∫ t, G t ∂ν) + ∫ t, R t ∂ν := by
  intro ν s W Q G R
  let ψ := fun t => s t ^ 3 * W t * (‖f t‖ ^ 2 / t)
  let P := fun t => W t * ‖D t - dslope f 0 t‖ ^ 2
  let F := fun t => Q t - G t - P t
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cq : ContinuousOn (dslope f 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨hf, (hd 0 (by norm_num)).differentiableAt⟩
  have hq (t : ℝ) (ht : t ≠ 0) : dslope f 0 t = (1 / t) • f t := by
    rw [dslope_of_ne f ht, slope_def_module, h₀, sub_zero, sub_zero, one_div]
  have cw : ContinuousOn W (Icc (-1) 1) :=
    continuousOn_const.add (continuousOn_const.mul cs)
  have hc : ContinuousOn ψ (Icc (-1) 1) := by
    refine (((cs.pow 3).mul cw).mul (hf.inner (𝕜 := ℝ) cq)).congr ?_
    intro t _
    change ψ t = s t ^ 3 * W t * ⟪f t, dslope f 0 t⟫
    unfold ψ
    by_cases ht : t = 0
    · simp [ht, h₀]
    rw [hq t ht, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have cQ : ContinuousOn Q (Icc (-1) 1) := cw.mul (hD.norm.pow 2)
  have cG : ContinuousOn G (Icc (-1) 1) :=
    (continuousOn_const.add (continuousOn_const.mul cs)).mul (hf.norm.pow 2)
  have cP : ContinuousOn P (Icc (-1) 1) := cw.mul ((hD.sub cq).norm.pow 2)
  have cF : ContinuousOn (fun t => s t ^ 2 * F t) (Icc (-1) 1) :=
    (cs.pow 2).mul ((cQ.sub cG).sub cP)
  have hF (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) (hne : t ≠ 0) :
      HasDerivAt ψ (s t ^ 2 * F t) t := by
    unfold F P
    rw [hq t hne]
    exact hb_gap_derivative B hne
      (by linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]) (hd t ht)
  have he : ψ 1 - ψ (-1) = 0 := by norm_num [ψ, s]
  have hlo := self_radial_compare (G := fun _ => 0) hc cF
    (fun t ht hn => by simpa only [sub_zero] using hF t ht hn) (fun _ => le_rfl)
  have chi : ContinuousOn (fun t => -(s t ^ 2 * F t)) (Icc (-1) 1) := cF.neg
  have hhi := self_radial_compare (G := fun _ => 0) hc.neg chi
    (fun t ht hn => by simpa only [sub_zero] using (hF t ht hn).neg) (fun _ => le_rfl)
  rw [he] at hlo
  rw [Pi.neg_apply, Pi.neg_apply, intervalIntegral.integral_neg] at hhi
  have hν : (∫ t, F t ∂ν) = 0 := by
    unfold ν
    rw [self_signed_law a ha, self_signed_density]
    refine mul_eq_zero_of_right _ ?_
    change (∫ t in (-1 : ℝ)..1, s t ^ 2 * F t) = 0
    linarith only [hlo, hhi, he]
  have iQ : Integrable Q ν := self_pair_integrable a ha cQ
  have iG : Integrable G ν := self_pair_integrable a ha cG
  have iP : Integrable P ν := self_pair_integrable a ha cP
  have hp : P =ᵐ[ν] R := by
    filter_upwards [self_pair_ae a ha] with t ht
    unfold P R
    rw [hq t ht]
  refine ⟨iQ, iG, iP.congr hp, ?_⟩
  unfold F at hν
  rw [integral_sub (iQ.sub' iG) iP, integral_sub iQ iG, integral_congr_ae hp] at hν
  linarith only [hν]

end HarmonicMap
