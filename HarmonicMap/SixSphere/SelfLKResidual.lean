module

public import HarmonicMap.SixSphere.SelfLEProj
import HarmonicMap.SixSphere.SelfGapHeight
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The radius-weighted gap for the even residual

III.6B.2 of `main.tex`, (EV5). The two vanishing moments imply
centering for the weight `1 - t ^ 2`, which yields the gap twelve.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Removing the two even low modes preserves regularity and gives the weighted gap. -/
theorem self_lk_residual (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let H := fun t => f t - selfLEProj ν f t
    ∃ T : ℝ → ℝ, ContinuousOn H (Icc (-1) 1) ∧ ContinuousOn T (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, H (-t) = H t) ∧
      (∀ t ∈ Ioo (-1) 1, HasDerivAt H (T t / s t) t) ∧
      12 * (∫ t, s t * H t ^ 2 ∂ν) ≤ ∫ t, s t * T t ^ 2 ∂ν := by
  intro ν s H
  let q := fun t : ℝ => t ^ 2 - 1 / 7
  let b := ∫ t, q t * f t ∂ν
  let T := fun t => D t - 147 / 2 * t * s t * b
  have ch : ContinuousOn H (Icc (-1) 1) :=
    hf.sub (self_le_proj_continuous ν f).continuousOn
  have ct : ContinuousOn T (Icc (-1) 1) := hD.sub (by unfold s; fun_prop)
  have eh (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : H (-t) = H t := by
    unfold H selfLEProj
    rw [he t ht, neg_sq]
  have dh (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt H (T t / s t) t := by
    have hs : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]
    have dp := (((((hasDerivAt_id' t).pow 2).sub_const (1 / 7 : ℝ)).const_mul
      (147 / 4 : ℝ)).mul_const b).const_add (∫ z, f z ∂ν)
    refine ((hd t ht).sub dp).congr_deriv ?_
    unfold T s
    norm_num
    field_simp
    ring
  refine ⟨T, ch, ct, eh, dh, ?_⟩
  have hm : (∫ t, s t * H t ∂ν) = 0 := by
    obtain ⟨h₀, h₂, -⟩ := self_le_residual a ha hf
    change (∫ t, H t ∂ν) = 0 at h₀
    change (∫ t, q t * H t ∂ν) = 0 at h₂
    have ih : Integrable H ν := self_pair_integrable a ha ch
    have iq : Integrable (fun t => q t * H t) ν :=
      self_pair_integrable a ha (((continuousOn_id.pow 2).sub continuousOn_const).mul ch)
    have eq (t : ℝ) : s t * H t = 6 / 7 * H t - q t * H t := by
      unfold s q
      ring
    simp_rw [eq]
    rw [integral_sub (ih.const_mul _) iq, integral_const_mul, h₀, h₂, mul_zero, sub_zero]
  have hw : ContinuousOn (fun t => t ^ (2 * 0) * (1 - t ^ 2) ^ (1 + 2) * T t ^ 2)
      (Icc (-1) 1) := by fun_prop
  have hg := self_gap_height a ha 0 1 ch eh hw (fun t ht _ => dh t ht) 0
    (by simpa only [mul_zero, pow_zero, one_mul, pow_one, sub_zero] using hm)
  norm_num at hg
  exact hg

end HarmonicMap
