module

public import HarmonicMap.SixSphere.SelfLGScalar
public import HarmonicMap.SixSphere.SelfLGTrace
public import HarmonicMap.SixSphere.SelfLGEntries
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# The trace row of (EV2)

III.6B.1 and III.6C.1 of `main.tex`. Substitute the trace normalization
into the common scalar comparison.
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

/-- The integrated trace estimate in (EV2). -/
theorem self_lg_trace_row (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let B := fun t => 6.3536 + 1.14 * s t
    let E := (∫ t, B t * D t ^ 2 ∂ν) - 50.2 * (∫ t, W t ^ 2 ∂ν) -
      13.5 * (∫ t, s t * W t ^ 2 ∂ν)
    let H := fun b v t => selfLFTrace b v t (W t) (D t)
    (∫ t, Real.sqrt (s t) * W t ∂ν) = 0 →
      (∫ t, H 1 0 t ^ 2 ∂ν) / 20 + (∫ t, H 0 1 t ^ 2 ∂ν) / 280 ≤
        8.30 * 1 * E + ∫ t, selfLGTrace (t ^ 2) * W t ^ 2 ∂ν := by
  intro ν s B E H h₀
  have hp : Continuous selfLGTrace := by unfold selfLGTrace; fun_prop
  exact self_lg_scalar a ha 1 6 5 (-10) 720 1 selfLGTrace hp (by norm_num) (by norm_num)
    self_lg_trace hw hD he hd H h₀ (fun b v t => self_lg_h b v t (W t) (D t))

end HarmonicMap
