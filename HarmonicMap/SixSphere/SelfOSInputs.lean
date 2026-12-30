module

public import HarmonicMap.SixSphere.SelfOSMean
public import HarmonicMap.SixSphere.SelfOSSquare
public import HarmonicMap.SixSphere.SelfOSMoments
public import HarmonicMap.SixSphere.SelfOSCenter
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfOCHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The weighted moments for the three potential terms

III.5F.4 of `main.tex`. Use the same normalized function for
the potential and the two geometric multipliers.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The centered moment data, in the normalization of the projection in (5F.3). -/
theorem self_os_inputs (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let e := fun t => 2 * (t / r t)
    let V := fun t => selfOSPotential (r t)
    let x := fun t : ℝ => t ^ 2 / 4
    let m := 15 * Real.pi / 64
    let F := fun t => e t ^ 2 * (V t - -0.60) ^ 2
    let G := fun t => e t ^ 2 * (r t - m) ^ 2
    let H := fun t => e t ^ 2 * (x t - 3 / 28) ^ 2
    Integrable (fun t => e t ^ 2 * V t) ν ∧ Integrable (fun t => e t ^ 2 * r t) ν ∧
      Integrable (fun t => e t ^ 2 * x t) ν ∧ Integrable F ν ∧ Integrable G ν ∧
      Integrable H ν ∧ -0.616 ≤ (∫ t, e t ^ 2 * V t ∂ν) ∧
      (∫ t, F t ∂ν) ≤ 0.53 ^ 2 ∧ (∫ t, G t ∂ν) ≤ 0.172 ^ 2 ∧ (∫ t, H t ∂ν) ≤ 0.0585 ^ 2 := by
  intro ν r e V x m F G H
  let w := fun t : ℝ => 4 * t ^ 2 / (1 - t ^ 2)
  have hw : ∀ᵐ t ∂ν, e t ^ 2 = w t := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    unfold e w r
    rw [mul_pow, div_pow, Real.sq_sqrt ht.le]
    ring
  have hi (P : ℝ → ℝ) (hp : Continuous P) :
      Integrable (fun t => e t ^ 2 * P t) ν := by
    have h := self_oc_inverse a ha (F := fun t => 4 * t ^ 2 * P t)
      (by fun_prop)
    refine h.congr ?_
    filter_upwards [hw] with t ht
    rw [ht]
    unfold w
    ring
  have he (P : ℝ → ℝ) : (fun t => e t ^ 2 * P t) =ᵐ[ν] fun t => w t * P t := by
    filter_upwards [hw] with t ht
    rw [ht]
  have h₀ := he V
  have h₁ : F =ᵐ[ν] fun t => w t * (V t + 0.60) ^ 2 := by
    unfold F
    simp only [sub_neg_eq_add]
    exact he _
  have h₂ := he (fun t => (r t - m) ^ 2)
  have h₃ := he (fun t => (x t - 3 / 28) ^ 2)
  obtain ⟨ia, ha'⟩ := self_os_mean a ha
  obtain ⟨ib, hb⟩ := self_os_square a ha
  obtain ⟨ic, id', hc, hd⟩ := self_os_moments a ha
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  refine ⟨ia.congr h₀.symm, hi r cr, hi x (by unfold x; fun_prop), ib.congr h₁.symm,
    ic.congr h₂.symm, id'.congr h₃.symm, ha'.le.trans_eq (integral_congr_ae h₀.symm),
    (integral_congr_ae h₁).le.trans (hb.le.trans (by norm_num)),
    (integral_congr_ae h₂).le.trans hc.le, (integral_congr_ae h₃).le.trans hd.le⟩

end HarmonicMap
