module

public import HarmonicMap.SixSphere.SelfOSRegular
public import HarmonicMap.SixSphere.SelfOSZero
public import HarmonicMap.SixSphere.SelfOCFiveContinuous
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two odd matrix comparisons integrated together

III.5F.1–2 of `main.tex`. The two payments in (5E.2) are
charged against the nontrace part of (AK1) and (OC4).
The weight in (5F.3) still contains the allocation B*x/4.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_integrate {ν : Measure ℝ} {A D T G R W : ℝ → ℝ}
    (iA : Integrable A ν) (iD : Integrable D ν) (iT : Integrable T ν)
    (iG : Integrable G ν) (iR : Integrable R ν) (iW : Integrable W ν)
    (eW : (∫ t, W t ∂ν) = 0) {q n g : ℝ}
    (he : ∀ᵐ t ∂ν, q * A t + n * D t + T t ≤ G t + g * R t + W t) :
    q * (∫ t, A t ∂ν) + n * (∫ t, D t ∂ν) + (∫ t, T t ∂ν) ≤
      (∫ t, G t ∂ν) + g * (∫ t, R t ∂ν) := by
  have iL : Integrable (fun t => q * A t + n * D t) ν := (iA.const_mul q).add (iD.const_mul n)
  have iJ : Integrable (fun t => G t + g * R t) ν := iG.add (iR.const_mul g)
  have h : (∫ t, q * A t + n * D t + T t ∂ν) ≤ ∫ t, G t + g * R t + W t ∂ν :=
    integral_mono_ae (iL.add iT) (iJ.add iW) he
  rw [integral_add iL iT, integral_add iJ iW,
    integral_add (iA.const_mul q) (iD.const_mul n), integral_add iG (iR.const_mul g),
    integral_const_mul, integral_const_mul, integral_const_mul, eW, add_zero] at h
  exact h

/-- The nontrace (OS) charges and both remainders in the signed height law. -/
theorem self_os_integral (a : 𝔼) (ha : ‖a‖ = 1) {O E : ℝ → 𝕄}
    (co : ContinuousOn O (Icc (-1) 1)) (ce : ContinuousOn E (Icc (-1) 1))
    (ho : O 0 = 0) (dO : ∀ t ∈ Ioo (-1) 1, HasDerivAt O ((1 - t ^ 2)⁻¹ • E t) t)
    (p : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let U := fun t => selfAKSym (E t)
    let V := fun t => selfAKSkew (E t)
    let A := fun t => 5 / 36 * (‖selfOCFiveSB t (r t) (O t) (E t)‖ ^ 2 / 20 +
      ‖selfOCFiveSV t (r t) (O t) (E t)‖ ^ 2 / 280)
    let D := fun t => 1 / 12 * (‖selfOCFiveNB t (r t) (O t) (E t)‖ ^ 2 / 20 +
      ‖selfOCFiveNV t (r t) (O t) (E t)‖ ^ 2 / 280)
    let B := fun t => selfWRBc + 1.14 * s t
    let R := fun t => (0.83 + 1.375 * t ^ 2 / s t) * (‖S t‖ ^ 2 + ‖N t‖ ^ 2) +
      0.60 / s t * (‖U t - (s t / t) • S t‖ ^ 2 + ‖V t - (s t / t) • N t‖ ^ 2)
    let C := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let G := fun t => B t * ‖U t - selfAKShift t • S t‖ ^ 2 +
      B t * ‖V t - selfAKShift t • N t‖ ^ 2 +
      selfAKOddBound p (S t) (N t) 0 t + (C - 1.30 * r t) * ‖S t‖ ^ 2 - 0.734 * ‖N t‖ ^ 2
    let T := fun t => 3 * ‖U t - (1 / t) • S t‖ ^ 2 +
      (selfOSPotential (r t) + (5.64 - 6.70 * p) * r t + C) * ‖S t‖ ^ 2 + 1.55 * ‖N t‖ ^ 2
    Integrable R ν ∧ Integrable G ν ∧ Integrable T ν ∧
      (0.014 + 0.009 * g) * (∫ t, A t ∂ν) + 0.030 * (∫ t, D t ∂ν) + (∫ t, T t ∂ν) ≤
        (∫ t, G t ∂ν) + g * (∫ t, R t ∂ν) := by
  intro ν s r S N U V A D B R C G T
  obtain ⟨cs, cs', cn, cn', -, -⟩ := self_oc_five_continuous co ce
  have iA : Integrable A ν := self_pair_integrable a ha
    (continuousOn_const.mul (((cs.norm.pow 2).div_const _).add ((cs'.norm.pow 2).div_const _)))
  have iD : Integrable D ν := self_pair_integrable a ha
    (continuousOn_const.mul (((cn.norm.pow 2).div_const _).add ((cn'.norm.pow 2).div_const _)))
  obtain ⟨iR, iG, iT⟩ := self_os_regular a ha co ce ho dO p
  obtain ⟨iW, eW⟩ := self_os_zero a ha co ce ho dO g
  refine ⟨iR, iG, iT, os_integrate iA iD iT iG iR iW eW ?_⟩
  filter_upwards [self_pair_ae a ha, (self_angular_poles a ha).1] with t ht hs
  exact self_os_collect (O t) (E t) p ht hs hg

end HarmonicMap
