module

public import HarmonicMap.SixSphere.SelfFEForm
public import HarmonicMap.SixSphere.SelfEvenProjection
public import HarmonicMap.SixSphere.SelfWRBessel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Integrability in the six strong coordinates

III.5C.1–2 of `main.tex`. The singular projected profile is square
integrable with weight s by the second projection. For the round energy
use the signed height density at the poles.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Coordinate integration in the four terms of the even form. -/
theorem self_fe_integrals (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → 𝔽} {m b : 𝔽}
    (hF : ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1))
    (hD : ∀ i, ContinuousOn (fun t => D t i) (Icc (-1) 1)) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let f := fun t => F t - (m + (21 / 8 * (t ^ 2 - 1 / 7)) • b)
    let g := fun t => D t - (21 / 4 * t * s t) • b
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) • b
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    (∫ t, selfFEForm c t ‖D t‖ ‖F t‖ ∂ν) =
      (∑ i, ∫ t, selfFEForm c t (D t i) (F t i) ∂ν) ∧
    (∫ t, ‖g t‖ ^ 2 / s t ∂ν) = (∑ i, ∫ t, g t i ^ 2 / s t ∂ν) ∧
    (∫ t, s t * ‖F t - P t‖ ^ 2 ∂ν) = (∑ i, ∫ t, s t * (F t i - P t i) ^ 2 ∂ν) ∧
    (∫ t, (4.2 + 10 * s t) * ‖f t‖ ^ 2 ∂ν) =
      ∑ i, ∫ t, (4.2 + 10 * s t) * f t i ^ 2 ∂ν := by
  intro ν s f g P hm hb
  have hi (i : Fin 6) : Integrable (fun t => g t i ^ 2 / s t) ν := by
    have h : ContinuousOn (fun t => g t i) (Icc (-1) 1) := by
      simp only [g, s, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      exact (hD i).sub (by fun_prop)
    exact self_wr_energy_integrable a ha h
  have hj (i : Fin 6) : Integrable (fun t => s t * (F t i - P t i) ^ 2) ν := by
    have h := (self_even_projection a ha (hF i)).1.integrable_sq
    rw [hm i, hb i] at h
    refine h.congr ((self_angular_poles a ha).1.mono fun t ht => ?_)
    simp only [P, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mul_pow, Real.sq_sqrt ht.le]
  have hk (i : Fin 6) : Integrable (fun t => (4.2 + 10 * s t) * f t i ^ 2) ν := by
    have h : ContinuousOn (fun t => f t i) (Icc (-1) 1) := by
      simp only [f, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact (hF i).sub (by fun_prop)
    exact self_pair_integrable a ha ((show ContinuousOn (fun t => 4.2 + 10 * s t)
      (Icc (-1) 1) by unfold s; fun_prop).mul (h.pow 2))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← integral_finsetSum _ (fun i _ => self_fe_integrable a ha (hF i) (hD i) c)]
    exact integral_congr_ae (ae_of_all _ fun t => by
      simp only [selfFEForm, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
        Finset.sum_add_distrib])
  · simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    exact integral_finsetSum _ fun i _ => hi i
  · simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => hj i
  · simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => hk i

end HarmonicMap
