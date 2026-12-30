module

public import HarmonicMap.SixSphere.SelfMGIdentity
public import HarmonicMap.SixSphere.SelfMGMode
public import HarmonicMap.SixSphere.SelfMGParts
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# The polarized form against the third mode

III.6B.4 of `main.tex`. Integration by parts leaves only
the third and fifth coefficients once the radius is removed.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The first row of the constant-weight part of the energy in (ET2). -/
theorem self_mg_row (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, Real.sqrt (1 - t ^ 2) * W t ∂ν) = 0 →
      selfMGForm ν W D selfMGThree selfMGT =
        selfMGD * (∫ t, selfMGThree t * W t ∂ν) - selfMGC * (∫ t, selfMGFive t * W t ∂ν) := by
  intro ν h₀
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let σ := Real.sqrt (32 / 2079)
  let J := fun t => r t * (-19 / 9 + 233 * t ^ 2 / 9 - 30 * (t ^ 2) ^ 2) / σ
  let k := 6.3536 * (128 / 891) / σ
  have hj : (∫ t, D t * selfMGT t ∂ν) = ∫ t, W t * J t ∂ν := self_mg_parts a ha hw hD hd
  obtain ⟨h₃, -, h₅, -⟩ := self_mg_mode
  have hr : Continuous r := by unfold r; fun_prop
  have cj : Continuous J := by unfold J; fun_prop
  have i₁ : Integrable (fun t => W t * J t) ν :=
    self_pair_integrable a ha (hw.mul cj.continuousOn)
  have i₂ : Integrable (fun t => W t * selfMGThree t) ν :=
    self_pair_integrable a ha (hw.mul h₃.continuousOn)
  have i₃ : Integrable (fun t => selfMGThree t * W t) ν :=
    self_pair_integrable a ha (h₃.continuousOn.mul hw)
  have i₅ : Integrable (fun t => selfMGFive t * W t) ν :=
    self_pair_integrable a ha (h₅.continuousOn.mul hw)
  have ir : Integrable (fun t => r t * W t) ν :=
    self_pair_integrable a ha (hr.continuousOn.mul hw)
  have i₀ : Integrable (fun t => selfMGD * (selfMGThree t * W t) -
      selfMGC * (selfMGFive t * W t)) ν :=
    (i₃.const_mul selfMGD).sub (i₅.const_mul selfMGC)
  have eq : selfMGForm ν W D selfMGThree selfMGT =
      selfMGD * (∫ t, selfMGThree t * W t ∂ν) - selfMGC * (∫ t, selfMGFive t * W t ∂ν) -
        k * ∫ t, r t * W t ∂ν := by
    rw [selfMGForm, hj]
    simp only [← integral_const_mul]
    rw [← integral_sub (i₁.const_mul _) (i₂.const_mul _),
      ← integral_sub (i₃.const_mul _) (i₅.const_mul _),
      ← integral_sub i₀ (ir.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h : 6.3536 * J t - 50.2 * selfMGThree t =
        selfMGD * selfMGThree t - selfMGC * selfMGFive t - k * r t := self_mg_identity t
    linear_combination W t * h
  rw [eq, show (∫ t, r t * W t ∂ν) = 0 from h₀, mul_zero, sub_zero]

end HarmonicMap
