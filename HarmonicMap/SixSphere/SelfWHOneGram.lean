module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfWRSixEval
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gram matrix of the first three radial factors at angular degree one

III.4F.2 of `main.tex`, (WH6)–(WH8). Reflection separates the odd
factor from the two even factors. The radius and squared height
moments give the remaining entries.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Squared norms and pairwise orthogonality under the signed height law. -/
theorem self_wh_one_gram (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let p := fun t => r t * t
    let q := fun t => r t * (t ^ 2 - 1 / 9)
    (∫ t, r t ^ 2 ∂ν) = 6 / 7 ∧ (∫ t, p t ^ 2 ∂ν) = 2 / 21 ∧
      (∫ t, q t ^ 2 ∂ν) = 32 / 2079 ∧ (∫ t, r t * p t ∂ν) = 0 ∧
      (∫ t, r t * q t ∂ν) = 0 ∧ (∫ t, p t * q t ∂ν) = 0 := by
  intro ν r p q
  have ho (g : ℝ → ℝ) (hg : ∀ t, g (-t) = -g t) : (∫ t, g t ∂ν) = 0 := by
    have he : (∫ t, g (-t) ∂ν) = ∫ t, g t ∂ν :=
      (self_angular_reflect a).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g
    simp_rw [hg] at he
    rw [integral_neg] at he
    exact CharZero.eq_neg_self_iff.mp he.symm
  have hr : ∀ᵐ t ∂ν, r t ^ 2 = 1 - t ^ 2 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact Real.sq_sqrt ht.le
  refine ⟨(self_wr_moment a ha 2).1.trans (by norm_num [selfWRMoment]), ?_, ?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ ((self_wr_moment a ha 2).2.trans (by norm_num [selfWRMoment]))
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [p]
    ring
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha (1 / 81) (-19 / 81) (11 / 9) (-1) 0).trans
      (by norm_num))
    refine integral_congr_ae ?_
    filter_upwards [hr] with t ht
    unfold q
    rw [mul_pow, ht]
    ring
  · exact ho (fun t => r t * p t) fun t => by simp [p, r]
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha (-1 / 9) (10 / 9) (-1) 0 0).trans (by norm_num))
    refine integral_congr_ae ?_
    filter_upwards [hr] with t ht
    unfold q
    rw [← mul_assoc, ← sq, ht]
    ring
  · exact ho (fun t => p t * q t) fun t => by simp [p, q, r]

end HarmonicMap
