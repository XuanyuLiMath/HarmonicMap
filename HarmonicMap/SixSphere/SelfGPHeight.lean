module

public import HarmonicMap.SixSphere.SelfWRIntegral
public import HarmonicMap.Defs.SelfWRWeight
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two mean contributions to the fourth projection

III.4A.6, `main.tex` lines 14042–14064. The extra radius changes
the second and fourth height moments to one eighth and three
eightieths of the mean radius.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The mean terms for the fourth test and the weak trace coupling. -/
theorem self_gp_height (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    let u₀ : ℝ := 27.25 + 5 * 2.25 * 0.68 * 0.10 / (4 + 0.10)
    (∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) ∂ν) = M * 3 / 880 ∧
      (∫ t, r t * t ^ 2 * selfWRU (t ^ 2) ∂ν) = M * (u₀ / 8 + 3 * 1.625 / 80) := by
  intro ν r M u₀
  let f := fun t => t ^ 2 * r t
  let g := fun t => t ^ 2 * r t ^ 3
  have hf : Integrable f ν := self_pair_integrable a ha (by unfold f r; fun_prop)
  have hg : Integrable g ν := self_pair_integrable a ha (by unfold g r; fun_prop)
  have hm : (∫ t, f t ∂ν) = M / 8 := by
    have h := (self_wr_moment a ha 1).2
    norm_num [selfWRMoment] at h
    exact h
  have hn := (self_wr_moment a ha 3).2
  change (∫ t, g t ∂ν) = selfWRMoment M 3 / (7 + (3 : ℕ)) at hn
  norm_num [selfWRMoment] at hn
  have hr : ∀ᵐ t ∂ν, r t ^ 2 = 1 - t ^ 2 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact Real.sq_sqrt ht.le
  constructor
  · have he : (fun t => r t * t ^ 2 * (t ^ 2 - 3 / 11)) =ᵐ[ν]
        fun t => 8 / 11 * f t - g t := by
      filter_upwards [hr] with t ht
      unfold f g
      rw [pow_succ (r t) 2, ht]
      ring
    rw [integral_congr_ae he, integral_sub (hf.const_mul _) hg, integral_const_mul, hm, hn]
    ring
  · have he : (fun t => r t * t ^ 2 * selfWRU (t ^ 2)) =ᵐ[ν]
        fun t => (u₀ + 1.625) * f t - 1.625 * g t := by
      filter_upwards [hr] with t ht
      unfold f g u₀ selfWRU
      rw [pow_succ (r t) 2, ht]
      ring
    rw [integral_congr_ae he, integral_sub (hf.const_mul _) (hg.const_mul _),
      integral_const_mul, integral_const_mul, hm, hn]
    ring

end HarmonicMap
