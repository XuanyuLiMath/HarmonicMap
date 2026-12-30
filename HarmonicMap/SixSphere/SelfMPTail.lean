module

public import HarmonicMap.Defs.SelfMO
public import HarmonicMap.SixSphere.SelfMGOrthogonal
public import HarmonicMap.SixSphere.SelfMGMode
public import HarmonicMap.SixSphere.SelfWHSixRemove
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# The squared radial tail in (FL3)

III.6B.4 of `main.tex`. Removing the first, third and fifth unit modes
in turn preserves the coefficients of the remaining modes. The tail
is the integral of the square of the final residual.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The normalized radius is orthogonal to the third and fifth modes. -/
theorem self_mp_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Continuous selfMOOne ∧ (∫ t, selfMOOne t ^ 2 ∂ν) = 1 ∧
      (∫ t, selfMOOne t * selfMGThree t ∂ν) = 0 ∧ (∫ t, selfMOOne t * selfMGFive t ∂ν) = 0 := by
  intro ν
  obtain ⟨-, -, h₃, h₅, -⟩ := self_mg_orthogonal a ha
  have hr := (self_gap_radius a ha).2.1
  refine ⟨by unfold selfMOOne; fun_prop, ?_, ?_, ?_⟩
  · simp only [selfMOOne, div_pow, integral_div]
    rw [hr, Real.sq_sqrt (by norm_num)]
    norm_num
  · simp only [selfMOOne, div_mul_eq_mul_div, integral_div]
    rw [h₃, zero_div]
  · simp only [selfMOOne, div_mul_eq_mul_div, integral_div]
    rw [h₅, zero_div]

private theorem mp_remove (a : 𝔼) (ha : ‖a‖ = 1) {W F : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hf : Continuous F) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := ∫ t, F t * W t ∂ν
    let R := fun t => W t - p * F t
    (∫ t, F t ^ 2 ∂ν) = 1 →
      ContinuousOn R (Icc (-1) 1) ∧ (∫ t, R t ^ 2 ∂ν) = (∫ t, W t ^ 2 ∂ν) - p ^ 2 ∧
      ∀ G : ℝ → ℝ, Continuous G → (∫ t, F t * G t ∂ν) = 0 →
        (∫ t, G t * R t ∂ν) = ∫ t, G t * W t ∂ν := by
  intro ν p R hu
  refine ⟨hw.sub (continuousOn_const.mul hf.continuousOn), ?_, ?_⟩
  · simpa only [one_mul] using
      self_wh_six_remove a ha hw hf.continuousOn 1 (by rw [hu]; norm_num)
  · intro G hg ho
    have hi : Integrable (fun t => G t * W t) ν :=
      self_pair_integrable a ha (hg.continuousOn.mul hw)
    have hj : Integrable (fun t => F t * G t) ν :=
      self_pair_integrable a ha (hf.mul hg).continuousOn
    have he (t) : G t * R t = G t * W t - p * (F t * G t) := by
      unfold R
      rw [mul_sub, mul_comm (G t) (p * F t), mul_assoc]
    simp_rw [he]
    rw [integral_sub hi (hj.const_mul p), integral_const_mul, ho, mul_zero, sub_zero]

/-- Bessel's inequality for the three radial modes used in the first angular price. -/
theorem self_mp_tail (a : 𝔼) (ha : ‖a‖ = 1)
    {W : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    0 ≤ selfMOTail ν W := by
  intro ν
  obtain ⟨c₁, h₁, h₁₃, h₁₅⟩ := self_mp_one a ha
  obtain ⟨c₃, -, c₅, -⟩ := self_mg_mode
  obtain ⟨h₃, h₅, -, -, h₃₅⟩ := self_mg_orthogonal a ha
  obtain ⟨cw₁, e₁, o₁⟩ := mp_remove a ha hw c₁ h₁
  obtain ⟨cw₃, e₃, o₃⟩ := mp_remove a ha cw₁ c₃ h₃
  obtain ⟨-, e₅, -⟩ := mp_remove a ha cw₃ c₅ h₅
  rw [e₃, e₁, o₃ _ c₅ h₃₅, o₁ _ c₅ h₁₅, o₁ _ c₃ h₁₃] at e₅
  unfold selfMOTail
  rw [← e₅]
  exact integral_nonneg fun _ => sq_nonneg _

end HarmonicMap
