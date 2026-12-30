module

public import HarmonicMap.SixSphere.SelfLWRow
public import HarmonicMap.SixSphere.SelfXOBoundedPair
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Testing the constant projection in (6B.5)

III.6B.3 and III.6C.2–3 of `main.tex`. By orthogonality to the radius
we may subtract any multiple before applying Cauchy.
The choices in III.6C.2 are integers.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A scalar test against a profile orthogonal to the radius. -/
theorem self_lx_projection (a : 𝔼) (ha : ‖a‖ = 1) {W J : ℝ → ℝ} (b M : ℝ)
    (hw : ContinuousOn W (Icc (-1) 1)) (hj : ContinuousOn J (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, r t * W t ∂ν) = 0 →
    (∫ t, (J t - b * r t) ^ 2 ∂ν) ≤ M →
    (∫ t, W t * J t ∂ν) ^ 2 ≤ M * (∫ t, W t ^ 2 ∂ν) := by
  intro ν r h₀ hM
  let g := fun t => J t - b * r t
  have hr : Continuous r := by unfold r; fun_prop
  have hg : ContinuousOn g (Icc (-1) 1) := by unfold g; fun_prop
  have ig : Integrable (fun t => g t ^ 2) ν := self_pair_integrable a ha (hg.pow 2)
  have iw : Integrable (fun t => W t ^ 2) ν := self_pair_integrable a ha (hw.pow 2)
  have ip : Integrable (fun t => g t * W t) ν := self_pair_integrable a ha (hg.mul hw)
  have ih : Integrable (fun t => W t * J t) ν := self_pair_integrable a ha (hw.mul hj)
  have ir : Integrable (fun t => r t * W t) ν := self_pair_integrable a ha (hr.continuousOn.mul hw)
  have he : (∫ t, g t * W t ∂ν) = ∫ t, W t * J t ∂ν := by
    have h (t : ℝ) : g t * W t = W t * J t - b * (r t * W t) := by unfold g; ring
    simp_rw [h]
    rw [integral_sub ih (ir.const_mul b), integral_const_mul, h₀, mul_zero, sub_zero]
  rw [← he]
  exact (self_xo_cauchy ig iw ip (ae_of_all _ fun t =>
    ⟨sq_nonneg _, sq_nonneg _, (mul_pow (g t) (W t) 2).le⟩)).trans
      (mul_le_mul_of_nonneg_right hM (integral_nonneg fun _ => sq_nonneg _))

/-- A polynomial residual certificate bounds the mean of one entry in (6A.3). -/
theorem self_lx_entry (a : 𝔼) (ha : ‖a‖ = 1)
    (i j k l m n d e B V b M : ℝ) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let A := fun t => selfLWC i j k l m n B V (r t) * W t +
      t * selfLWD d e B V (r t) * D t
    (∫ t, r t * W t ∂ν) = 0 →
    (∫ t, (selfLWJ i j k l m n d e B V (r t) - b * r t) ^ 2 ∂ν) ≤ M →
      (∫ t, A t ∂ν) ^ 2 ≤ M * (∫ t, W t ^ 2 ∂ν) := by
  intro ν r A h₀ hM
  have hj : Continuous (selfLWJ i j k l m n d e B V) := by
    unfold selfLWJ selfLWC selfLWD selfLWDPrime selfLWNu selfLWNuPrime selfLWH selfLWA
      selfLGC selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV
    fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have he := self_lw_mean a ha i j k l m n d e B V hw hD hd
  refine le_trans (le_of_eq (congrArg (· ^ 2) he)) ?_
  exact self_lx_projection a ha b M hw (hj.comp hr).continuousOn h₀ hM

end HarmonicMap
