module

public import HarmonicMap.SixSphere.SelfOddProfiles
import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of the degree-five angular-one polynomial

III.3B.3 of `main.tex`, (DE5). The squared radius weights the two
orthogonality relations and the norm. The mean uses a single radius.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Orthogonality, squared norm and mean of the unnormalized fifth profile. -/
theorem self_hr_moments (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let q := fun t : ℝ => t ^ 4 - 6 / 13 * t ^ 2 + 3 / 143
    (∫ t, s t * q t ∂ν) = 0 ∧
      (∫ t, s t * t ^ 2 * q t ∂ν) = 0 ∧
      (∫ t, s t * q t ^ 2 ∂ν) = 32 / 2079 * (216 / 5577) ∧
      (∫ t, r t * q t ∂ν) = 9 * (75 * Real.pi / 256) / 11440 := by
  intro ν s r q
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha (3 / 143) (-69 / 143) (19 / 13) (-1) 0).trans
      (by norm_num))
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    unfold s q
    ring
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha 0 (3 / 143) (-69 / 143) (19 / 13) (-1)).trans
      (by norm_num))
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    unfold s q
    ring
  let σ₅ := Real.sqrt (32 / 2079 * (216 / 5577))
  have hp : 0 < σ₅ := by unfold σ₅; positivity
  have hq : q = fun t : ℝ => (t ^ 2) ^ 2 - 6 * t ^ 2 / 13 + 3 / 143 := by
    funext t
    unfold q
    ring
  obtain ⟨-, -, -, hn, -, -, -, -, hm, -⟩ := self_odd_profiles a ha
  have hn' : (∫ t, (r t * q t / σ₅) ^ 2 ∂ν) = 1 := by rw [hq]; exact hn
  have hm' : (∫ t, r t * q t / σ₅ ∂ν) = 9 * (75 * Real.pi / 256) / (11440 * σ₅) := by
    rw [hq]
    exact hm
  constructor
  · simp only [div_pow, integral_div] at hn'
    have hs : σ₅ ^ 2 = 32 / 2079 * (216 / 5577) := Real.sq_sqrt (by norm_num)
    rw [div_eq_iff (pow_ne_zero 2 hp.ne'), one_mul, hs] at hn'
    refine Eq.trans ?_ hn'
    apply integral_congr_ae
    filter_upwards [(self_gap_radius a ha).2.2] with t ht
    change r t ^ 2 = s t at ht
    rw [mul_pow, ht]
  · rw [integral_div, ← div_div] at hm'
    exact (div_left_inj₀ hp.ne').mp hm'

end HarmonicMap
