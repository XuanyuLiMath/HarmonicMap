module

public import HarmonicMap.SixSphere.SelfMZSubtract
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.Defs.SelfMZ
import Mathlib.Tactic.Linarith

/-!
# Two-vector radial data

III.7B.2 of `main.tex`. Keep the scalar witnesses in the first
three coefficients and use Cauchy only on the residual.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Pass from two scalar tables to the actual low source in (EV9). -/
theorem self_mz_row (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {x : ℝ → 𝔽} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hx : ∀ t ∈ Icc (-1 : ℝ) 1, x t = f t • b + g t • v)
    {l₀ u₀ l₁ u₁ l₂ u₂ w L₀ U₀ L₁ U₁ L₂ U₂ W : ℝ} (hw : 0 ≤ w) (hW : 0 ≤ W) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYTable ν f l₀ u₀ l₁ u₁ l₂ u₂ w →
    selfMYTable ν g L₀ U₀ L₁ U₁ L₂ U₂ W →
    selfMZRow ν x b v l₀ u₀ l₁ u₁ l₂ u₂ w L₀ U₀ L₁ U₁ L₂ U₂ W := by
  intro ν hu hv
  let F := fun t => f t • b + g t • v
  have he : x =ᵐ[ν] F := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact hx t (by constructor <;> nlinarith only [ht, sq_nonneg (1 - t), sq_nonneg (1 + t)])
  have hc (i : ℕ) : selfLLCoeff ν x i = selfLLCoeff ν F i := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    exact congrArg (selfZonal i t • ·) ht
  have ht : selfLRTail ν x =ᵐ[ν] selfLRTail ν F := by
    unfold selfLRTail
    simp_rw [hc]
    filter_upwards [he] with t ht
    rw [ht]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hu
  obtain ⟨k₀, k₁, k₂, k₃⟩ := hv
  obtain ⟨hi, hj⟩ := self_mz_pair a ha hf hg b v
  refine ⟨?_, _, _, _, _, _, _, ⟨h₀, h₁, h₂⟩, ⟨k₀, k₁, k₂⟩, (hc 0).trans (hi 0),
    (hc 2).trans (hi 2), (hc 4).trans (hi 4), ?_⟩
  · have h : Continuous F := (hf.smul continuous_const).add (hg.smul continuous_const)
    exact h.continuousOn.congr hx
  · refine le_trans (le_of_eq ?_) (self_mz_norm a ha
      (self_lr_tail_continuous ν hf.continuousOn) (self_lr_tail_continuous ν hg.continuousOn)
      b v hw hW h₃ k₃)
    apply integral_congr_ae
    filter_upwards [ht] with t he'
    exact congrArg (fun y : 𝔽 => ‖y‖ ^ 2) (he'.trans (hj t))

end HarmonicMap
