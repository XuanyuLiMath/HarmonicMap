module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two trace functionals in one weighted square

III.4A.6, `main.tex` lines 14042–14093. Center the first functional
using orthogonality to the radius. Retain the cross term with its sign.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_three_integrals {ν : Measure ℝ} {f g h : ℝ → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) (a b c : ℝ) :
    let F := fun z => a * f z + b * g z + c * h z
    Integrable F ν ∧ (∫ z, F z ∂ν) =
      a * (∫ z, f z ∂ν) + b * (∫ z, g z ∂ν) + c * (∫ z, h z ∂ν) := by
  intro F
  refine ⟨((hf.const_mul a).add (hg.const_mul b)).add (hh.const_mul c), ?_⟩
  have he := integral_add ((hf.const_mul a).add (hg.const_mul b)) (hh.const_mul c)
  simp only [Pi.add_apply] at he
  unfold F
  rw [he, integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul,
    integral_const_mul, integral_const_mul]

private theorem gp_dual_point {r s t : ℝ} (hr : r ^ 2 = s) (ht : 0 < t)
    (L D A B y : ℝ) :
    let w := s / t
    (-(L ^ 2)) * (w * A ^ 2) + 2 * D * L * (w * A * B) + -(D ^ 2) * (w * B ^ 2) ≤
      14.7 ^ 2 * (t * y ^ 2) + 29.4 * L * (r * A * y) + -(29.4 * D) * (r * B * y) := by
  intro w
  have hw : t * w = r ^ 2 := (mul_div_cancel₀ s ht.ne').trans hr.symm
  apply le_of_mul_le_mul_left _ ht
  have he : t * (-(L ^ 2) * (w * A ^ 2) + 2 * D * L * (w * A * B) +
      -(D ^ 2) * (w * B ^ 2)) = -(r ^ 2 * (L * A - D * B) ^ 2) := by
    rw [← hw]
    ring
  rw [he]
  linarith only [sq_nonneg (14.7 * t * y + r * (L * A - D * B))]

/-- A lower bound on the trace form in terms of its two-by-two moment matrix. -/
theorem self_gp_dual (a : 𝔼) (ha : ‖a‖ = 1) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-1) 1)) (L D : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun z : ℝ => z ^ 2
    let s := fun z => 1 - x z
    let r := fun z => Real.sqrt (s z)
    let A := fun z => x z - 1 / 25
    let B := fun z => x z * (x z - 3 / 11)
    let w := fun z => s z / (x z + 1 / 25)
    let Q := ∫ z, w z * A z ^ 2 ∂ν
    let S := ∫ z, w z * A z * B z ∂ν
    let T := ∫ z, w z * B z ^ 2 ∂ν
    let V := ∫ z, r z * x z * h z ∂ν
    let W := ∫ z, r z * x z * (x z - 3 / 11) * h z ∂ν
    (∫ z, r z * h z ∂ν) = 0 →
    -(Q * L ^ 2 - 2 * D * S * L + D ^ 2 * T) / 14.7 ≤
      14.7 * (∫ z, (x z + 1 / 25) * h z ^ 2 ∂ν) + 2 * L * V - 2 * D * W := by
  intro ν x s r A B w Q S T V W h₀
  have hw : Continuous w := by
    unfold w s x
    exact (continuous_const.sub (continuous_id.pow 2)).div
      ((continuous_id.pow 2).add continuous_const) fun z => by
        exact (by positivity : 0 < z ^ 2 + 1 / 25).ne'
  have hV : (∫ z, r z * A z * h z ∂ν) = V := by
    have he (z : ℝ) : r z * A z * h z =
        r z * x z * h z - 1 / 25 * (r z * h z) := by unfold A; ring
    have hu : Integrable (fun z => r z * x z * h z) ν :=
      self_pair_integrable a ha (by unfold r s x; fun_prop)
    have hv : Integrable (fun z => 1 / 25 * (r z * h z)) ν :=
      self_pair_integrable a ha (by unfold r s x; fun_prop)
    simp_rw [he]
    rw [integral_sub hu hv, integral_const_mul, h₀, mul_zero, sub_zero]
  have hW : (∫ z, r z * B z * h z ∂ν) = W := by
    unfold W B
    simp only [mul_assoc]
  obtain ⟨i₁, e₁⟩ := gp_three_integrals
    (self_pair_integrable a ha (f := fun z => w z * A z ^ 2) (by unfold A x; fun_prop))
    (self_pair_integrable a ha (f := fun z => w z * A z * B z) (by unfold A B x; fun_prop))
    (self_pair_integrable a ha (f := fun z => w z * B z ^ 2) (by unfold B x; fun_prop))
    (-(L ^ 2)) (2 * D * L) (-(D ^ 2))
  obtain ⟨i₂, e₂⟩ := gp_three_integrals
    (self_pair_integrable a ha (f := fun z => (x z + 1 / 25) * h z ^ 2) (by unfold x; fun_prop))
    (self_pair_integrable a ha (f := fun z => r z * A z * h z) (by unfold r A s x; fun_prop))
    (self_pair_integrable a ha (f := fun z => r z * B z * h z) (by unfold r B s x; fun_prop))
    (14.7 ^ 2) (29.4 * L) (-(29.4 * D))
  have he := integral_mono_ae i₁ i₂ (by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    exact gp_dual_point (Real.sq_sqrt (show 0 ≤ s z from hz.le))
      (by unfold x; positivity : 0 < x z + 1 / 25) L D (A z) (B z) (h z))
  rw [e₁, e₂, hV, hW] at he
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 14.7)).mpr
  unfold Q S T
  linarith only [he]

end HarmonicMap
