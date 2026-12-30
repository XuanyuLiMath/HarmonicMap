module

public import HarmonicMap.SixSphere.SelfWHSixPair
import Mathlib.Tactic.Ring

/-!
# Mass remaining after projection

III.4F.2 of `main.tex`. The mixed term of a separated mode and
its residual vanishes by the same test as in the pairing.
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
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Remove a single separated angular profile from the first mode. -/
theorem self_wh_six_split (a : 𝔼) (ha : ‖a‖ = 1) {h : ℝ → ℝ} {V : ℝ → 𝓗}
    (hh : ContinuousOn h (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (v : 𝓗) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let U := fun t => h t • v
    let R := fun t => V t - U t
    (∫ t, h t * ⟪R t, v⟫ ∂ν) = 0 →
    (∫ t, ‖R t‖ ^ 2 ∂ν) = (∫ t, ‖V t‖ ^ 2 ∂ν) - ∫ t, ‖U t‖ ^ 2 ∂ν := by
  intro ν U R ho
  have hu : ContinuousOn U (Icc (-1) 1) := hh.smul continuousOn_const
  have hr : ContinuousOn R (Icc (-1) 1) := hv.sub hu
  have iu : Integrable (fun t => ‖U t‖ ^ 2) ν := self_pair_integrable a ha (hu.norm.pow 2)
  have ir : Integrable (fun t => ‖R t‖ ^ 2) ν := self_pair_integrable a ha (hr.norm.pow 2)
  have ii : Integrable (fun t => h t * ⟪R t, v⟫) ν :=
    self_pair_integrable a ha (hh.mul (hr.inner (𝕜 := ℝ) continuousOn_const))
  have is : Integrable (fun t => ‖R t‖ ^ 2 + ‖U t‖ ^ 2) ν := ir.add iu
  have he (t) : ‖V t‖ ^ 2 =
      ‖R t‖ ^ 2 + ‖U t‖ ^ 2 + 2 * (h t * ⟪R t, v⟫) := by
    have h' : R t + U t = V t := sub_add_cancel _ _
    have e := norm_add_sq_real (R t) (U t)
    rw [h'] at e
    rw [e, show U t = h t • v from rfl, real_inner_smul_right]
    ring
  simp_rw [he]
  rw [integral_add is (ii.const_mul 2), integral_add ir iu, integral_const_mul, ho]
  ring

end HarmonicMap
