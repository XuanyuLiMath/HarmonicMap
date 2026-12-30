module

public import HarmonicMap.SixSphere.SelfGPHeight
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The signed fourth moment and the linear trace cost

III.4A.6, `main.tex` lines 14042–14064. Split the angular trace
into its constant and centered even parts before using either
functional.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The fourth moment in (4A.3) and the trace contribution with two factors of height. -/
theorem self_gp_profile (a : 𝔼) (ha : ‖a‖ = 1) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-1) 1)) (ε : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    let u₀ : ℝ := 27.25 + 5 * 2.25 * 0.68 * 0.10 / (4 + 0.10)
    let H := fun t => ε / M + h t
    let V := ∫ t, r t * t ^ 2 * h t ∂ν
    let W := ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * h t ∂ν
    (∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * (1 - H t) ∂ν) = (M - ε) * 3 / 880 - W ∧
    (∫ t, r t * t ^ 2 * selfWRU (t ^ 2) * H t ∂ν) =
      ε * (u₀ / 8 + 3 * 1.625 / 80) + (u₀ + 3 / 11 * 1.625) * V + 1.625 * W := by
  intro ν r M u₀ H V W
  obtain ⟨hm, hu⟩ := self_gp_height a ha
  have hM : 0 < M := lt_trans (by norm_num) self_radial_reference_bounds.1
  let f := fun t => r t * t ^ 2
  let g := fun t => r t * t ^ 2 * (t ^ 2 - 3 / 11)
  let q := fun t => r t * t ^ 2 * selfWRU (t ^ 2)
  change (∫ t, g t ∂ν) = M * 3 / 880 at hm
  change (∫ t, q t ∂ν) = M * (u₀ / 8 + 3 * 1.625 / 80) at hu
  have ig : Integrable g ν := self_pair_integrable a ha (by unfold g r; fun_prop)
  have iq : Integrable q ν := self_pair_integrable a ha (by unfold q r selfWRU; fun_prop)
  have iw : Integrable (fun t => g t * h t) ν :=
    self_pair_integrable a ha (by unfold g r; fun_prop)
  have iv : Integrable (fun t => f t * h t) ν :=
    self_pair_integrable a ha (by unfold f r; fun_prop)
  constructor
  · have he (t : ℝ) : r t * t ^ 2 * (t ^ 2 - 3 / 11) * (1 - H t) =
        (1 - ε / M) * g t - g t * h t := by unfold H g; ring
    simp_rw [he]
    rw [integral_sub (ig.const_mul _) iw, integral_const_mul, hm]
    change (1 - ε / M) * (M * 3 / 880) - W = _
    field_simp
  · have he (t : ℝ) : r t * t ^ 2 * selfWRU (t ^ 2) * H t =
        ε / M * q t + ((u₀ + 3 / 11 * 1.625) * (f t * h t) + 1.625 * (g t * h t)) := by
      unfold H f g q u₀ selfWRU
      ring
    have hi := integral_add (iq.const_mul (ε / M))
      ((iv.const_mul (u₀ + 3 / 11 * 1.625)).add (iw.const_mul 1.625))
    simp only [Pi.add_apply] at hi
    simp_rw [he]
    rw [hi, integral_add (iv.const_mul _) (iw.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hu]
    change ε / M * (M * (u₀ / 8 + 3 * 1.625 / 80)) +
      ((u₀ + 3 / 11 * 1.625) * V + 1.625 * W) = _
    rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']
    exact (add_assoc _ _ _).symm

end HarmonicMap
