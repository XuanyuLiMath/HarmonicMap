module

public import HarmonicMap.SixSphere.SelfMSLow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The rescaled mean on the two low polynomials

III.6B.4 of `main.tex`. Transfer the derivative with the fraction .16 on
the trace and the full symmetric and skew columns.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- The differentiated mean and the scaled trace use the same cylindrical coordinate. -/
theorem self_mt_low (a : 𝔼) (ha : ‖a‖ = 1) (b v m : 𝔽)
    {W D : ℝ → 𝓦} (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (dw : ∀ t ∈ Ioo (-1) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Q := fun t : ℝ => (21 / 4 * t * (1 - t ^ 2)) • b
    let X := fun t => selfMEForm b v (P t) t (1 - 0.16) (1 - 0) (1 - 0)
      (W t).1 (W t).2.1 (W t).2.2 (D t).1 (D t).2.1 (D t).2.2
    let Y := fun t => selfMSLow b v (P t) (Q t) t (W t)
    Integrable Y ν ∧ (∫ t, X t ∂ν) = ∫ t, Y t ∂ν := by
  intro ν P Q X Y
  let k : ℝ := 1 - 0.16
  let T := fun w : 𝓦 => (k * w.1, w.2)
  have cw : ContinuousOn (fun t => T (W t)) (Icc (-1) 1) :=
    (continuousOn_const.mul hw.fst).prodMk hw.snd
  have cd : ContinuousOn (fun t => T (D t)) (Icc (-1) 1) :=
    (continuousOn_const.mul hd.fst).prodMk hd.snd
  have dt (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun z => T (W z)) ((1 - t ^ 2)⁻¹ • T (D t)) t := by
    have h := dw t ht
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ (𝕄 × 𝕄)).hasFDerivAt.comp_hasDerivAt t h
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ (𝕄 × 𝕄)).hasFDerivAt.comp_hasDerivAt t h
    refine ((h₁.const_mul k).prodMk h₂).congr_deriv ?_
    apply Prod.ext
    · change k * ((1 - t ^ 2)⁻¹ * (D t).1) = (1 - t ^ 2)⁻¹ * (k * (D t).1)
      ring
    · rfl
  have hp : Continuous P := by unfold P; fun_prop
  have hq : Continuous Q := by unfold Q; fun_prop
  have dp (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt P ((1 - t ^ 2)⁻¹ • Q t) t := by
    have hs : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    have h : HasDerivAt (fun z : ℝ => 21 / 8 * (z ^ 2 - 1 / 7)) (21 / 4 * t) t := by
      refine (((hasDerivAt_pow 2 t).sub_const (1 / 7)).const_mul (21 / 8)).congr_deriv ?_
      norm_num
      ring
    unfold Q
    rw [smul_smul, mul_comm (21 / 4 * t), inv_mul_cancel_left₀ hs.ne']
    exact (h.smul_const b).const_add m
  obtain ⟨-, hi, he⟩ := self_ms_low a ha b v cw cd hp.continuousOn hq.continuousOn dt dp
  refine ⟨hi, ?_⟩
  simp only [X, selfMEForm, sub_zero, one_smul]
  exact he

end HarmonicMap
