module

public import HarmonicMap.SixSphere.SelfEvenProjection
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Vector mass of the weighted projection

III.5C.3 of `main.tex`. Recover the six remaining units of weighted
mass by subtracting Q from the full mass. The squared residual is
integrable even at the poles of the projected profile.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The second projection in (SC3), summed over the six strong coordinates. -/
theorem self_sc_delta (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽} {m b : 𝔽}
    (hF : ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) • b
    let Q := 6 / 7 * ‖m‖ ^ 2 - 1 / 7 * ⟪m, b⟫ + 5 / 56 * ‖b‖ ^ 2
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    Integrable (fun t => s t * ‖F t - P t‖ ^ 2) ν ∧
      (∫ t, s t * ‖F t - P t‖ ^ 2 ∂ν) = (∫ t, s t * ‖F t‖ ^ 2 ∂ν) - Q := by
  intro ν s P Q hm hb
  have h (i : Fin 6) :
      Integrable (fun t => s t * (F t i - P t i) ^ 2) ν ∧
      (∫ t, s t * (F t i - P t i) ^ 2 ∂ν) =
        (∫ t, s t * F t i ^ 2 ∂ν) -
          (6 / 7 * m i ^ 2 - 1 / 7 * m i * b i + 5 / 56 * b i ^ 2) := by
    obtain ⟨hr, _, _, _, he, _⟩ := self_even_projection a ha (hF i)
    rw [hm i, hb i] at hr he
    refine ⟨hr.integrable_sq.congr ?_, ?_⟩
    · filter_upwards [(self_angular_poles a ha).1] with t ht
      simp only [P, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_pow,
        Real.sq_sqrt ht.le]
    · simpa only [P, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using he
  have cs : Continuous s := continuous_const.sub (continuous_id.pow 2)
  have hi (i : Fin 6) : Integrable (fun t => s t * F t i ^ 2) ν :=
    self_pair_integrable a ha (cs.continuousOn.mul ((hF i).pow 2))
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1, integral_finsetSum _ fun i _ => hi i]
  simp_rw [fun i => (h i).2]
  simp only [Q, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply',
    conj_trivial, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]

end HarmonicMap
