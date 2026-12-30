module

public import HarmonicMap.SixSphere.SelfNEPoint
public import HarmonicMap.SixSphere.SelfNETrace
public import HarmonicMap.SixSphere.SelfNESym
public import HarmonicMap.SixSphere.SelfNEPure
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring

/-!
# The fixed signed pair before the inverse

III.7B.3 of `main.tex`. Substitute both scalar sets of moments
on the frame. The symmetric cross coefficient already combines both orders.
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

/-- Exact integration of the terms preceding the fixed inverse in (EV10). -/
theorem self_ne_exact (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) (h : ℝ)
    (S : 𝕄) (hs : Sᵀ = S) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let X := ‖b‖ ^ 2
    let V := ‖v‖ ^ 2
    let Y := ⟪b, v⟫
    let B := ⟪b, toEuclideanLin S b⟫
    let Z := ⟪b, toEuclideanLin S v⟫
    let W := ⟪v, toEuclideanLin S v⟫
    (∫ t, selfLAZeroLow b v (selfLCMean b v t) t h S ∂ν) + (∫ t, selfLCCost b v t ∂ν) =
      h * ((-61070931811 / 7207200000 + 8848143 / 2621440 * Real.pi) * X +
        (-189302759 / 6864000 - 35000127 / 1048576 * Real.pi) * Y +
        (-6387791 / 252000 + 5267025 / 65536 * Real.pi) * V) +
      (9095475973 / 171600000 * B - 648280687 / 8008000 * Z - 3692209 / 42000 * W) /
        Real.sqrt 6 + (705707 / 423500 * X - 1.12 * Y + 2.8 * V) := by
  intro ν X V Y B Z W
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  have h₁ : (∫ t, selfLAZeroLow b v (selfLCMean b v t) t h S ∂ν) =
      ∫ t, h * selfNEH X Y V (r t) + selfNES B Z W (r t) / Real.sqrt 6 ∂ν := by
    apply integral_congr_ae
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact (self_ne_point b v S hs h t ht.le).1
  have h₂ : (∫ t, selfLCCost b v t ∂ν) = ∫ t, selfNEC X Y V (r t) ∂ν := by
    apply integral_congr_ae
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact (self_ne_point b v S hs h t ht.le).2
  have i₁ : Integrable (fun t => h * selfNEH X Y V (r t)) ν := by
    apply self_pair_integrable a ha
    dsimp only [selfNEH, r]
    fun_prop
  have i₂ : Integrable (fun t => selfNES B Z W (r t) / Real.sqrt 6) ν := by
    apply self_pair_integrable a ha
    dsimp only [selfNES, r]
    fun_prop
  rw [h₁, h₂, integral_add i₁ i₂, integral_const_mul, integral_div]
  rw [self_ne_trace a ha, self_ne_sym a ha, self_ne_pure a ha]

end HarmonicMap
