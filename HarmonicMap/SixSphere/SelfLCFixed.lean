module

public import HarmonicMap.SixSphere.SelfLCCoefficients
public import HarmonicMap.SixSphere.SelfLBLift
public import HarmonicMap.SixSphere.SelfLBRows
public import HarmonicMap.SixSphere.SelfLBMaps
import Mathlib.Tactic.Ring

/-!
# Combining the three low sources on the quadratic

III.6A.1 and III.6A.5 of `main.tex`. Collect the cross term of the polynomial mean
and the two linear terms from the shifted squares against the same
angular field.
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

/-- Pointwise collection of (EV9) after transferring the derivative of the shifted square. -/
theorem self_lc_fixed (b v : 𝔽) (h₀ : ℝ) (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (t : ℝ) {y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    let r := Real.sqrt (1 - t ^ 2)
    let x := t ^ 2
    let P := selfLCMean b v t
    let W := (28 / Real.sqrt 5) • P -
      (15 * Real.sqrt 5 / 2 * (1 - 9.4 * x + 7.2 * x ^ 2)) • b
    selfLBFixed b v h₀ S t y +
        216 * r * ⟪selfModeContract (selfLBField S), selfModeAxis P y⟫ + selfLBY W y =
      selfLCLow b v h₀ S t y := by
  intro r x P W
  obtain ⟨A, B, L, Y, ha, hb, hl, hY⟩ := self_lb_maps y
  obtain ⟨he, hf, hg⟩ := self_lc_coefficients b v t
  have hz (a : 𝔽) : selfLBB 0 a y = 0 := by
    rw [← hb, map_zero]
    rfl
  have hw (a : 𝔽) : selfLBL 0 a y = 0 := by
    rw [← hl, map_zero]
    rfl
  have hv : selfLCVector b v h₀ t =
      W - (h₀ * (Real.sqrt 5 / 6)) • (selfLAU b v t + selfLAH b v t) := rfl
  rw [self_lb_first S hs ht P hy, selfLCLow, he, hf, hg, hv]
  simp only [selfLBFixed, selfLBFull, selfLBSource, hz, hw, self_lb_lift_sym S hs ht]
  simp only [← ha, ← hb, ← hY, map_add, map_sub, map_smul, smul_eq_mul]
  unfold r P
  ring

end HarmonicMap
