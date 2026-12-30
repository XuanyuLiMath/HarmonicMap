module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfAKAverage
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radial moments of the mean coefficient in (AK2)

III.5A.3 of `main.tex`. Evaluate the three polynomials in the radius
against the signed height law and combine them in the potential.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The three exact moments and the resulting lower bound on the mean potential. -/
theorem self_ak_moments (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let x := fun t => 1 - r t ^ 2
    let k := fun t => 1 + 0.10 * x t
    let lam := fun t => 5.1 * k t ^ 2 - 4.5 * 0.68 * k t
    let D := fun t => r t * (39.6812 - 9.8865 * x t)
    let V₀ := fun t => 30.15375 * r t ^ 2 - 3.2385 * r t ^ 4 - 0.14025 * r t ^ 6
    let V := fun t => -6 * lam t - D t + 0.75 * V₀ t
    let M := 75 * Real.pi / 256
    (∫ t, lam t ∂ν) = 2.04 + 0.714 / 7 + 0.051 / 21 ∧
      (∫ t, D t ∂ν) = 38.4453875 * M ∧
      (∫ t, V₀ t ∂ν) = 23.2815 ∧
      -30.81 < ∫ t, V t ∂ν := by
  intro ν r x k lam D V₀ V M
  have eval (f : ℝ → ℝ) (n : ℕ) (c : ℕ → ℝ)
      (hf : ∀ t, f t = ∑ j ∈ range n, c j * r t ^ j) :
      (∫ t, f t ∂ν) = ∑ j ∈ range n, c j * selfWRMoment M j :=
    (integral_congr_ae (ae_of_all ν hf)).trans (self_wr_polynomial_integral a ha n c).1
  have hl : (∫ t, lam t ∂ν) = 2.04 + 0.714 / 7 + 0.051 / 21 := by
    let c : ℕ → ℝ
      | 0 => 2.805
      | 2 => -0.816
      | 4 => 0.051
      | _ => 0
    refine (eval lam 5 c ?_).trans ?_
    · intro t
      norm_num [sum_range_succ, c, lam, k, x]
      ring
    · norm_num [sum_range_succ, c, selfWRMoment]
  have hd : (∫ t, D t ∂ν) = 38.4453875 * M := by
    let c : ℕ → ℝ
      | 1 => 29.7947
      | 3 => 9.8865
      | _ => 0
    refine (eval D 4 c ?_).trans ?_
    · intro t
      norm_num [sum_range_succ, c, D, x]
      ring
    · norm_num [sum_range_succ, c, selfWRMoment]
      ring
  have hv : (∫ t, V₀ t ∂ν) = 23.2815 := by
    let c : ℕ → ℝ
      | 2 => 30.15375
      | 4 => -3.2385
      | 6 => -0.14025
      | _ => 0
    refine (eval V₀ 7 c ?_).trans ?_
    · intro t
      norm_num [sum_range_succ, c, V₀]
      ring
    · norm_num [sum_range_succ, c, selfWRMoment]
  refine ⟨hl, hd, hv, ?_⟩
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have il : Integrable lam ν := self_pair_integrable a ha (by unfold lam k x; fun_prop)
  have id₀ : Integrable D ν := self_pair_integrable a ha (by unfold D x; fun_prop)
  have iv : Integrable V₀ ν := self_pair_integrable a ha (by unfold V₀; fun_prop)
  unfold V
  rw [integral_add ((il.const_mul (-6)).sub' id₀) (iv.const_mul 0.75),
    integral_sub (il.const_mul (-6)) id₀, integral_const_mul, integral_const_mul, hl, hd, hv]
  exact self_ak_average_potential

end HarmonicMap
