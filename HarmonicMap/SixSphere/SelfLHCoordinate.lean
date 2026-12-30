module

public import HarmonicMap.SixSphere.SelfLHInner
public import HarmonicMap.SixSphere.SelfLHGap
public import HarmonicMap.SixSphere.SelfLHRadius
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp

/-!
# The projected quadratic in one angular direction

III.6B.1 of `main.tex`. Multiply by the radius before applying
the even radial gap and keep the full second-mode correction.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two terms in the bracket of (EV3) for an arbitrary angular coordinate. -/
theorem self_lh_coordinate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) (w : E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let X := fun t => ⟪selfLHRem ν f t, w⟫ ^ 2
    let Y := fun t => ⟪D t, w⟫ ^ 2 + (1 - 6 * t ^ 2) * ⟪f t, w⟫ ^ 2
    Integrable X ν ∧ Integrable Y ν ∧
      36 * (∫ t, X t ∂ν) + 14 * ⟪selfLHQ ν f, w⟫ ^ 2 ≤ ∫ t, Y t ∂ν := by
  intro ν X Y
  let F := fun t => ⟪f t, w⟫
  let G := fun t => ⟪D t, w⟫
  have cF : ContinuousOn F (Icc (-1) 1) := hf.inner (𝕜 := ℝ) continuousOn_const
  have cG : ContinuousOn G (Icc (-1) 1) := hD.inner (𝕜 := ℝ) continuousOn_const
  have dF (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F (G t / (1 - t ^ 2)) t := by
    refine ((hd t ht).inner ℝ (hasDerivAt_const t w)).congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_smul_left, div_eq_inv_mul]
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let U := fun t => r t * F t
  let A := fun t => r t * (G t - t * F t)
  have cU : ContinuousOn U (Icc (-1) 1) := by unfold U r; fun_prop
  have cA : ContinuousOn A (Icc (-1) 1) := by unfold A r; fun_prop
  have eU (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : U (-t) = U t := by
    unfold U r F
    rw [neg_sq, he t ht]
  obtain ⟨dU, hY⟩ := self_lh_radius a ha cF cG dF
  obtain ⟨hx, hq⟩ := self_lh_inner a ha hf w
  have cR := self_lh_continuous ν hf
  refine ⟨self_pair_integrable a ha ((cR.inner (𝕜 := ℝ) continuousOn_const).pow 2),
    self_pair_integrable a ha ?_, ?_⟩
  · change ContinuousOn (fun t => G t ^ 2 + (1 - 6 * t ^ 2) * F t ^ 2) _
    fun_prop
  · have hx' : X = fun t => (U t - selfLEProj ν U t) ^ 2 :=
      funext fun t => congrArg (fun x : ℝ => x ^ 2) (hx t)
    rw [hx', hq]
    exact (self_lh_gap a ha cU cA eU dU).trans_eq hY

end HarmonicMap
