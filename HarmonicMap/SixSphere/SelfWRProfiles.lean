module

public import HarmonicMap.SixSphere.SelfZonalParity
public import HarmonicMap.SixSphere.SelfZonalByParts
import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfZonalLow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even and odd profiles of the weak average

III.4A.1, `main.tex` lines 13618–13629. Reflection reverses
the sign of the derivative. Removing the linear projection
leaves an odd function orthogonal to signed height.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Regularity, parity and vanishing first moment of the two remainders. -/
theorem self_wr_profiles (a : 𝔼) (ha : ‖a‖ = 1) {y D : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt y (D t / (1 - t ^ 2)) t) (α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let f := fun t => (y t + y (-t)) / 2
    let g := fun t => (y t - y (-t)) / 2 - α * t
    let P := fun t => (D t - D (-t)) / 2
    let Q := fun t => (D t + D (-t)) / 2 - α * s t
    (∫ t, t * y t ∂ν) = α / 7 →
    ContinuousOn f (Icc (-1) 1) ∧ ContinuousOn P (Icc (-1) 1) ∧
    (∀ t ∈ Ioo (-1) 1, HasDerivAt f (P t / s t) t) ∧
    (∀ t ∈ Icc (-1) 1, f (-t) = f t) ∧
    ContinuousOn g (Icc (-1) 1) ∧ ContinuousOn Q (Icc (-1) 1) ∧
    (∀ t ∈ Ioo (-1) 1, HasDerivAt g (Q t / s t) t) ∧
    (∀ t ∈ Icc (-1) 1, g (-t) = -g t) ∧
    (∫ t, t * g t ∂ν) = 0 := by
  intro ν s f g P Q h₀
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) := by
    intro t ht
    exact ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hyr : ContinuousOn (fun t => y (-t)) (Icc (-1) 1) :=
    hy.comp continuousOn_id.neg hn
  have hDr : ContinuousOn (fun t => D (-t)) (Icc (-1) 1) :=
    hD.comp continuousOn_id.neg hn
  have hf : ContinuousOn f (Icc (-1) 1) := (hy.add hyr).div_const 2
  have hg : ContinuousOn g (Icc (-1) 1) :=
    ((hy.sub hyr).div_const 2).sub (continuousOn_const.mul continuousOn_id)
  have hr (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun z => y (-z)) (-(D (-t) / s t)) t := by
    have h := (hd (-t) ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩).comp t (hasDerivAt_neg' t)
    rw [neg_sq, mul_neg_one] at h
    exact h
  have he (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : f (-t) = f t := by
    unfold f
    rw [neg_neg, add_comm]
  refine ⟨hf, (hD.sub hDr).div_const 2, ?_, he, hg,
    ((hD.add hDr).div_const 2).sub (by unfold s; fun_prop), ?_, ?_, ?_⟩
  · intro t ht
    refine (((hd t ht).add (hr t ht)).div_const 2).congr_deriv ?_
    unfold P s
    ring
  · intro t ht
    have hs : s t ≠ 0 := by
      unfold s
      exact (show 0 < 1 - t ^ 2 from by
        nlinarith only [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]).ne'
    refine ((((hd t ht).sub (hr t ht)).div_const 2).sub
      ((hasDerivAt_id' t).const_mul α)).congr_deriv ?_
    change (D t / s t - -(D (-t) / s t)) / 2 - α * 1 = Q t / s t
    unfold Q
    field_simp
    ring
  · intro t _
    unfold g
    rw [neg_neg]
    ring
  · have h₁ : (∫ t, t * f t ∂ν) = 0 := by
      have h : selfZonalCoeff ν f 1 = 0 := (self_zonal_even a ha he 1 (by decide)).1
      rw [(self_zonal_low ν f).2, mul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero (self_zonal_c_pos 0).ne')
    have h₂ : (∫ t, t ^ 2 ∂ν) = 1 / 7 := by
      have h := (self_even_moments a ha 1).2.1
      norm_num at h ⊢
      exact h
    have h₃ : (∫ t, t * y t ∂ν) = (∫ t, t * f t ∂ν) + (∫ t, t * g t ∂ν) +
        α * (∫ t, t ^ 2 ∂ν) := by
      have i₁ : Integrable (fun t => t * f t) ν :=
        self_pair_integrable a ha (continuousOn_id.mul hf)
      have i₂ : Integrable (fun t => t * g t) ν :=
        self_pair_integrable a ha (continuousOn_id.mul hg)
      have i₃ : Integrable (fun t => α * t ^ 2) ν :=
        (self_pair_integrable a ha (continuousOn_id.pow 2)).const_mul α
      have i₄ := integral_add (i₁.add i₂) i₃
      simp only [Pi.add_apply] at i₄
      rw [← integral_const_mul, ← integral_add i₁ i₂, ← i₄]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      unfold f g
      ring
    linarith only [h₀, h₁, h₂, h₃, congrArg (α * ·) h₂]

end HarmonicMap
