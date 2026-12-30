module

public import HarmonicMap.SixSphere.SelfFOMoments
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The retained odd mean costs

III.4F and III.5D.4 of `main.tex`. Separate (WH9) from the
odd terms of (XO) using the vector coefficient of the same
angular mean.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The odd charge from (FO3) in the variables of the retained inequality. -/
theorem self_hb_odd_correction {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (χ τ : ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let Y := fun t (i : Fin 6) => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (Y t i - Y (-t) i) / 2)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let V := fun t => ∫ η, P (u (X t η)) ∂σ
    let W := fun t => (2 : ℝ)⁻¹ • (V t - V (-t))
    let o := WithLp.toLp 2 (fun i : Fin 6 => selfZonalCoeff ν (fun t => F t i) 3)
    let o₃ := ∫ t, selfZonal 3 t • W t ∂ν
    let C := fun t => (1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ) * ‖F t‖ ^ 2
    let A := fun t => (1 + 6 * s t) * ‖F t‖ ^ 2
    Integrable A ν ∧
      (∫ t, C t ∂ν) + (0.84 + 0.38 * τ) * ‖o‖ ^ 2 =
        (∫ t, A t ∂ν) + (2.6 * χ + 0.09) * (∫ t, ‖W t‖ ^ 2 ∂ν) +
          2 * (∫ t, t ^ 2 * ‖W t‖ ^ 2 ∂ν) + (0.84 + 0.38 * τ) * ‖o₃‖ ^ 2 := by
  intro B a ν s X Y F P V W o o₃ C A
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cf, -, -, hw, ho⟩ := self_fo_moments hu hA
  have co : o = o₃ := ho 3
  have hf : F =ᵐ[ν] W := hw
  have ca : ContinuousOn (fun t => 1 + 6 * s t) (Icc (-1) 1) := by unfold s; fun_prop
  have ia : Integrable A ν := self_pair_integrable a ha (ca.mul (cf.norm.pow 2))
  have iw : Integrable (fun t => ‖W t‖ ^ 2) ν := by
    refine (self_pair_integrable a ha (cf.norm.pow 2)).congr ?_
    filter_upwards [hf] with t h
    exact congrArg (fun v : 𝔽 => ‖v‖ ^ 2) h
  have ix : Integrable (fun t => t ^ 2 * ‖W t‖ ^ 2) ν := by
    refine (self_pair_integrable a ha ((continuousOn_id.pow 2).mul (cf.norm.pow 2))).congr ?_
    filter_upwards [hf] with t h
    exact congrArg (fun v : 𝔽 => t ^ 2 * ‖v‖ ^ 2) h
  let k := 2.6 * χ + 0.09
  have i' : Integrable (fun t => A t + k * ‖W t‖ ^ 2) ν := ia.add (iw.const_mul k)
  refine ⟨ia, ?_⟩
  rw [co, ← integral_const_mul, ← integral_const_mul, ← integral_add ia (iw.const_mul k),
    ← integral_add i' (ix.const_mul 2)]
  refine congrArg (fun v : ℝ => v + (0.84 + 0.38 * τ) * ‖o₃‖ ^ 2) (integral_congr_ae ?_)
  filter_upwards [hf] with t h
  unfold C A k
  rw [h]
  ring

end HarmonicMap
