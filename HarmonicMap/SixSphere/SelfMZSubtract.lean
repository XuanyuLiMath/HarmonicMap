module

public import HarmonicMap.SixSphere.SelfMZPair
public import HarmonicMap.SixSphere.SelfMZNorm
public import HarmonicMap.SixSphere.SelfLRTail
public import HarmonicMap.Defs.SelfMY
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subtracting the signed trace correction

III.7B.2 of `main.tex`. Take the linear combination in each
low moment and bound only the tail by the triangle inequality.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The trace correction in the two scalar lowering entries of (EV9). -/
theorem self_mz_subtract (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {h q : ℝ} (hh : 0 ≤ h) (hq : 0 ≤ q) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t => f t - h * g t
    (∫ t, ‖selfLRTail ν f t‖ ^ 2 ∂ν) ≤ (0 : ℝ) ^ 2 →
    (∫ t, ‖selfLRTail ν g t‖ ^ 2 ∂ν) ≤ q ^ 2 →
    (∀ i, selfLLCoeff ν F i = selfLLCoeff ν f i - h * selfLLCoeff ν g i) ∧
      (∫ t, ‖selfLRTail ν F t‖ ^ 2 ∂ν) ≤ (h * q) ^ 2 := by
  intro ν F hu hv
  have he : F = fun t => f t • (1 : ℝ) + g t • (-h) := by
    funext t
    simp only [F, smul_eq_mul]
    ring
  rw [he]
  obtain ⟨hc, ht⟩ := self_mz_pair a ha hf hg 1 (-h)
  constructor
  · intro i
    rw [hc, smul_eq_mul, smul_eq_mul]
    ring
  · have he' := self_mz_norm a ha (self_lr_tail_continuous ν hf.continuousOn)
      (self_lr_tail_continuous ν hg.continuousOn) 1 (-h) le_rfl hq hu hv
    refine le_trans (le_of_eq ?_) (he'.trans (le_of_eq ?_))
    · exact integral_congr_ae (ae_of_all _ fun t =>
        congrArg (fun y : ℝ => ‖y‖ ^ 2) (ht t))
    · rw [zero_mul, zero_add, norm_neg, Real.norm_eq_abs, abs_of_nonneg hh, mul_comm q h]

end HarmonicMap
