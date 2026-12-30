module

public import HarmonicMap.SixSphere.SelfOERead
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The remaining symmetric numerator

III.7D.3 of `main.tex`. Include both constant
corrections in the mean component, leaving the ordered
products unchanged.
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

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- Reassemble the three components of the numerator in (FI24). -/
theorem self_oe_first (S C : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0) (b v : 𝔽)
    {t : ℝ} (ht : 0 < t) (u : ℝ) (a c : 𝓡) (f h : 𝓒) (w z : 𝓡) :
    let R := selfNTRead selfNTUnitR (selfNTSym S b v a f w)
    let P := selfNTRead selfNTUnitR (selfNTSym S b v c h z)
    let k := selfNYK 0.885 (selfNYZ t) t
    let W := selfOBWeight k ‖b‖ ‖v‖ ⟪b, v⟫ w z
    let φ := selfOBPhi k t u W
    let x := selfOEB S b v k a c f h
    let y := selfOEV S b v k a c f h
    selfNYFirst t u R P S C = t • (C + φ • S) + selfOEProduct b v x y := by
  intro R P k W φ x y
  have he : R + k • P = W • S + selfOEProduct b v x y :=
    self_oe_read S hs hz b v k a c f h w z
  have hφ : t * φ = W - 2 * u * selfNYThree + k * (selfMPFive * (37.6 * t - 2 * u)) := by
    unfold φ selfOBPhi
    rw [mul_add, mul_div_cancel₀ _ ht.ne', mul_sub]
    rw [show t * (2 * (u / t) * (selfNYThree + k * selfMPFive)) =
        2 * (t * (u / t)) * (selfNYThree + k * selfMPFive) by ring, mul_div_cancel₀ _ ht.ne']
    ring
  have hT : selfOEProduct b v x y = R + k • P - W • S := by rw [he, add_sub_cancel_left]
  rw [smul_add t, smul_smul, hφ, hT]
  unfold selfNYFirst
  change R + t • C - (2 * u * selfNYThree) • S +
    k • (P + (selfMPFive * (37.6 * t - 2 * u)) • S) = _
  module

end HarmonicMap
