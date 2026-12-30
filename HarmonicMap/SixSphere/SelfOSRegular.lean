module

public import HarmonicMap.SixSphere.SelfOSCollect
public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfOCHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integrability of the two odd matrix comparisons

III.5F.1–2 of `main.tex`. Use the derivative at zero to extend
each quotient. Only the summand coming from (OC4) has
a remaining inverse squared radius.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two prices and the retained energy are integrable across the equator and poles. -/
theorem self_os_regular (a : 𝔼) (ha : ‖a‖ = 1) {O E : ℝ → 𝕄}
    (co : ContinuousOn O (Icc (-1) 1)) (ce : ContinuousOn E (Icc (-1) 1))
    (ho : O 0 = 0) (dO : ∀ t ∈ Ioo (-1) 1, HasDerivAt O ((1 - t ^ 2)⁻¹ • E t) t)
    (p : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let U := fun t => selfAKSym (E t)
    let V := fun t => selfAKSkew (E t)
    let B := fun t => selfWRBc + 1.14 * s t
    let R := fun t => (0.83 + 1.375 * t ^ 2 / s t) * (‖S t‖ ^ 2 + ‖N t‖ ^ 2) +
      0.60 / s t * (‖U t - (s t / t) • S t‖ ^ 2 + ‖V t - (s t / t) • N t‖ ^ 2)
    let C := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let G := fun t => B t * ‖U t - selfAKShift t • S t‖ ^ 2 +
      B t * ‖V t - selfAKShift t • N t‖ ^ 2 +
      selfAKOddBound p (S t) (N t) 0 t + (C - 1.30 * r t) * ‖S t‖ ^ 2 - 0.734 * ‖N t‖ ^ 2
    let T := fun t => 3 * ‖U t - (1 / t) • S t‖ ^ 2 +
      (selfOSPotential (r t) + (5.64 - 6.70 * p) * r t + C) * ‖S t‖ ^ 2 + 1.55 * ‖N t‖ ^ 2
    Integrable R ν ∧ Integrable G ν ∧ Integrable T ν := by
  intro ν s r S N U V B R C G T
  obtain ⟨A, J, _, hA, hJ, -⟩ := self_ak_frame_maps
  have cq : ContinuousOn (dslope O 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨co, (dO 0 (by norm_num)).differentiableAt⟩
  let L := fun t => A (dslope O 0 t)
  let M := fun t => J (dslope O 0 t)
  have cl : ContinuousOn L (Icc (-1) 1) := A.continuous.comp_continuousOn cq
  have cm : ContinuousOn M (Icc (-1) 1) := J.continuous.comp_continuousOn cq
  have cs : ContinuousOn S (Icc (-1) 1) := by
    unfold S
    rw [← hA]
    exact A.continuous.comp_continuousOn co
  have cn : ContinuousOn N (Icc (-1) 1) := by
    unfold N
    rw [← hJ]
    exact J.continuous.comp_continuousOn co
  have cu : ContinuousOn U (Icc (-1) 1) := by
    unfold U
    rw [← hA]
    exact A.continuous.comp_continuousOn ce
  have cv : ContinuousOn V (Icc (-1) 1) := by
    unfold V
    rw [← hJ]
    exact J.continuous.comp_continuousOn ce
  have hr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hs : Continuous s := continuous_const.sub (continuous_id.pow 2)
  have hall : ∀ᵐ t ∂ν, L t = (1 / t) • S t ∧ M t = (1 / t) • N t := by
    filter_upwards [self_pair_ae a ha] with t ht
    unfold L M S N
    rw [← hA, ← hJ, dslope_of_ne O ht, slope_def_module, ho, sub_zero, sub_zero,
      A.map_smul, J.map_smul, one_div]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · let Q := fun t => ‖S t‖ ^ 2 + ‖N t‖ ^ 2
    let Y := fun t => 1.375 * t ^ 2 * Q t +
      0.60 * (‖U t - s t • L t‖ ^ 2 + ‖V t - s t • M t‖ ^ 2)
    have cQ : ContinuousOn Q (Icc (-1) 1) := (cs.norm.pow 2).add (cn.norm.pow 2)
    have cY : ContinuousOn Y (Icc (-1) 1) := by unfold Y; fun_prop
    refine (((self_pair_integrable a ha cQ).const_mul 0.83).add
      (self_oc_inverse a ha cY)).congr ?_
    filter_upwards [hall] with t ht
    change 0.83 * Q t + Y t / s t = R t
    unfold Y R Q
    rw [ht.1, ht.2, smul_smul, smul_smul, mul_one_div]
    ring
  · let b := fun t => selfOSNu (r t) * t
    let H := fun t => B t * ‖U t - (s t • L t + b t • S t)‖ ^ 2 +
      B t * ‖V t - (s t • M t + b t • N t)‖ ^ 2 +
      selfAKOddBound p (S t) (N t) 0 t + (C - 1.30 * r t) * ‖S t‖ ^ 2 - 0.734 * ‖N t‖ ^ 2
    have cb : Continuous b := by unfold b selfOSNu; fun_prop
    have cB : ContinuousOn B (Icc (-1) 1) := by unfold B; fun_prop
    have cA : ContinuousOn (fun t => selfAKOddBound p (S t) (N t) 0 t) (Icc (-1) 1) := by
      simp only [selfAKOddBound, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, sub_zero]
      fun_prop
    have ch : ContinuousOn H (Icc (-1) 1) := by
      have c₁ := cB.mul ((cu.sub ((hs.continuousOn.smul cl).add
        (cb.continuousOn.smul cs))).norm.pow 2)
      have c₂ := cB.mul ((cv.sub ((hs.continuousOn.smul cm).add
        (cb.continuousOn.smul cn))).norm.pow 2)
      exact ((((c₁.add c₂).add cA).add ((continuousOn_const.sub
        (continuousOn_const.mul hr.continuousOn)).mul (cs.norm.pow 2))).sub
          (continuousOn_const.mul (cn.norm.pow 2)))
    refine (self_pair_integrable a ha ch).congr ?_
    filter_upwards [hall] with t ht
    unfold H G
    rw [ht.1, ht.2, smul_smul, smul_smul, mul_one_div, ← add_smul, ← add_smul]
    rfl
  · have cp : Continuous selfOSPotential := by
      unfold selfOSPotential selfOSU selfOSU' selfOSM selfOSPhi selfOSB selfOSNu selfOSCB selfOSCV
      fun_prop
    let H := fun t => 3 * ‖U t - L t‖ ^ 2 +
      (selfOSPotential (r t) + (5.64 - 6.70 * p) * r t + C) * ‖S t‖ ^ 2 + 1.55 * ‖N t‖ ^ 2
    have ch : ContinuousOn H (Icc (-1) 1) := by unfold H; fun_prop
    refine (self_pair_integrable a ha ch).congr ?_
    filter_upwards [hall] with t ht
    unfold H T
    rw [ht.1]

end HarmonicMap
