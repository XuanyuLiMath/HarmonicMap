module

public import HarmonicMap.SixSphere.SelfSCProducts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The cost of the vector test in the strong current

III.5C.3 of `main.tex`. Retain the sign of the mixed entry from the
affine test. The integral exists even though the integrand contains
the inverse squared radius.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem sc_expand (b v : 𝔽) (r s : ℝ) :
    ‖selfSCB r • b + selfSCV r • v‖ ^ 2 / s =
      (selfSCB r ^ 2 / s) * ‖b‖ ^ 2 + (selfSCB r * selfSCV r / s) * (2 * ⟪b, v⟫) +
      (selfSCV r ^ 2 / s) * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The error after integration of the affine test, before the factor 1/24. -/
theorem self_sc_residual (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let M := 75 * Real.pi / 256
    let R := fun t => ‖selfSCB (r t) • b + selfSCV (r t) • v‖ ^ 2 / s t
    Integrable R ν ∧ (∫ t, R t ∂ν) =
      selfSCBB M * ‖b‖ ^ 2 + 2 * selfSCBV M * ⟪b, v⟫ + selfSCVV M * ‖v‖ ^ 2 := by
  intro ν s r M R
  obtain ⟨ib, hb⟩ := self_sc_bb a ha
  obtain ⟨iz, hz⟩ := self_sc_bv a ha
  obtain ⟨iv, hv⟩ := self_sc_vv a ha
  have i₁ := ib.mul_const (‖b‖ ^ 2)
  have i₂ := iz.mul_const (2 * (⟪b, v⟫ : ℝ))
  have i₃ := iv.mul_const (‖v‖ ^ 2)
  have h := integral_add (i₁.add i₂) i₃
  simp only [Pi.add_apply] at h
  unfold R
  simp_rw [sc_expand]
  refine ⟨(i₁.add i₂).add i₃, ?_⟩
  rw [h, integral_add i₁ i₂, integral_mul_const, integral_mul_const, integral_mul_const]
  rw [hb, hz, hv]
  unfold M
  ring

end HarmonicMap
