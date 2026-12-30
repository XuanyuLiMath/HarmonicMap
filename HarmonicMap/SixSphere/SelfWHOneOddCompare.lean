module

public import HarmonicMap.Defs.SelfWHForm
public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.SelfWHOnePotential
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison with the odd round form

III.4F.1 of `main.tex`, (WH4). Put the angular contribution of degree
one into the full round energy. The remaining potential is bounded
below by an affine function of squared height.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓗" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))

private theorem wh_one_odd_point (z d y s B A U σ : ℝ) (hs : 0 < s)
    (hb : 7.0376 * s + 0.6763 ≤ s * B + σ)
    (hu : -58.24 + 8.25 * z ^ 2 ≤ U + 5 * A - 5 * B) :
    let R := (d ^ 2 + 5 * y ^ 2) / s
    7.0376 * (s * R) + 0.6763 * R - 58.24 * y ^ 2 + 8.25 * (z ^ 2 * y ^ 2) ≤
      (B + σ / s) * d ^ 2 + (U + 5 * (A + σ / s)) * y ^ 2 := by
  intro R
  have hr : 0 ≤ R := by unfold R; positivity
  calc
    _ = (7.0376 * s + 0.6763) * R + (-58.24 + 8.25 * z ^ 2) * y ^ 2 := by ring
    _ ≤ (s * B + σ) * R + (U + 5 * A - 5 * B) * y ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hb hr) (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
    _ = _ := by
      unfold R
      field_simp
      ring

/-- The lower form on angular degree one, expressed by the round and weighted energies. -/
theorem self_wh_one_odd_compare (a : 𝔼) (ha : ‖a‖ = 1) {V D : ℝ → 𝓗}
    (hv : ContinuousOn V (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun z => (‖D z‖ ^ 2 + 5 * ‖V z‖ ^ 2) / (1 - z ^ 2)
    let F := fun z => selfWHOneForm z ‖D z‖ ‖V z‖
    Integrable A ν → Integrable (fun z => (1 - z ^ 2) * A z) ν → Integrable F ν →
    7.0376 * (∫ z, (1 - z ^ 2) * A z ∂ν) + 0.6763 * (∫ z, A z ∂ν) -
      58.24 * (∫ z, ‖V z‖ ^ 2 ∂ν) + 8.25 * (∫ z, ‖z • V z‖ ^ 2 ∂ν) ≤ ∫ z, F z ∂ν := by
  intro ν A F ia isA iF
  have iv : Integrable (fun z => ‖V z‖ ^ 2) ν := self_pair_integrable a ha (hv.norm.pow 2)
  have iz : Integrable (fun z => ‖z • V z‖ ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_id.smul hv).norm.pow 2)
  have ie : Integrable (fun z => 7.0376 * ((1 - z ^ 2) * A z) + 0.6763 * A z) ν :=
    (isA.const_mul 7.0376).add (ia.const_mul 0.6763)
  have ib : Integrable (fun z => 7.0376 * ((1 - z ^ 2) * A z) + 0.6763 * A z -
      58.24 * ‖V z‖ ^ 2) ν := ie.sub (iv.const_mul 58.24)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (isA.const_mul 7.0376) (ia.const_mul 0.6763),
    ← integral_sub ie (iv.const_mul 58.24), ← integral_add ib (iz.const_mul 8.25)]
  refine integral_mono_ae (ib.add (iz.const_mul 8.25)) iF ?_
  filter_upwards [(self_angular_poles a ha).1] with z hz
  obtain ⟨-, -, hb, hu⟩ := self_wh_one_potential z hz
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact wh_one_odd_point z ‖D z‖ ‖V z‖ _ _ _ _ _ hz hb hu

end HarmonicMap
