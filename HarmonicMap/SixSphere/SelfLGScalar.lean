module

public import HarmonicMap.SixSphere.SelfLGSquare
public import HarmonicMap.SixSphere.SelfLGBound
public import HarmonicMap.SixSphere.SelfLGPoint
public import HarmonicMap.SixSphere.SelfLGContinuous
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The two-column estimate for one entry

III.6B.1 and III.6C.1 of `main.tex`. The row normalization is applied
only after the square of each column has been integrated.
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


private theorem lg_normalize (m H K : ℝ) :
    20 / m * H / 20 + 20 / m * K / 280 = (H + K / 14) / m := by ring

/-- The scalar form of (EV2) for any of the three normalized rows. -/
theorem self_lg_scalar (a : 𝔼) (ha : ‖a‖ = 1) (i j k d m α : ℝ)
    (P : ℝ → ℝ) (hp : Continuous P) (hα : 0 ≤ α) (hm : d ^ 2 / m = α * (25 / 9) / 20)
    (hc : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      selfLGPrice i j k d m r + α * selfLGL (1 - r ^ 2) ≤ P (1 - r ^ 2))
    {W D : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t)
    (H : ℝ → ℝ → ℝ → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let B := fun t => 6.3536 + 1.14 * s t
    let E := (∫ t, B t * D t ^ 2 ∂ν) - 50.2 * (∫ t, W t ^ 2 ∂ν) -
      13.5 * (∫ t, s t * W t ^ 2 ∂ν)
    let C := fun B V t => i * selfLFU B V t + j * selfLFM B V t + k * selfLFG B V t
    (∫ t, Real.sqrt (s t) * W t ∂ν) = 0 →
    (∀ B V t, H B V t ^ 2 = 20 / m * (C B V t * W t + t * (d * selfLFD B V t) * D t) ^ 2) →
      (∫ t, H 1 0 t ^ 2 ∂ν) / 20 + (∫ t, H 0 1 t ^ 2 ∂ν) / 280 ≤
        8.30 * α * E + ∫ t, P (t ^ 2) * W t ^ 2 ∂ν := by
  intro ν s B E C h₀ hh
  let r := fun t => Real.sqrt (s t)
  let X := fun B V t => selfLGPotential i j k d B V (r t) * W t ^ 2 +
    t ^ 2 * (d * selfLFD B V t) ^ 2 * D t ^ 2
  have hx (b v : ℝ) : ContinuousOn (X b v) (Icc (-1) 1) := by
    have h := self_lg_continuous i j k d b v
    unfold X r s selfLFD
    fun_prop
  have hq (b v : ℝ) : (∫ t, H b v t ^ 2 ∂ν) = 20 / m * (∫ t, X b v t ∂ν) := by
    simp_rw [hh]
    rw [integral_const_mul]
    exact congrArg (fun y => 20 / m * y) (self_lg_square a ha i j k d b v hw hD hd)
  rw [hq, hq, lg_normalize]
  apply self_lg_bound a ha m α hα hw hD he hd (hx 1 0) (hx 0 1) hp h₀
  exact fun t ht => self_lg_point i j k d m α P hm hc t (W t) (D t) ht

end HarmonicMap
