module

public import HarmonicMap.SixSphere.SelfCylDecompose
import HarmonicMap.SixSphere.SelfCylProfileMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Angular degree one after multiplication by height

III.4F.1, (WH4) of `main.tex`, lines 15620–15656. The weighted
derivative of the height product is continuous through both poles.
The round decomposition of that product gives its projected mass
and bounds the projected energy.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem wh_one_multiply_profile {U : ℝ → 𝓗} {V D : ℕ → ℝ → 𝓗}
    (hv : ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, V i t = (sphericalHarmonic 5 i).starProjection (U t)) ∧
      ContinuousOn (V i) (Icc (-1) 1) ∧ ContinuousOn (D i) (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (V i) ((1 - t ^ 2)⁻¹ • D i t) t) (i : ℕ) :
    let V' := fun t : ℝ => t • V i t
    let D' := fun t : ℝ => (1 - t ^ 2) • V i t + t • D i t
    (∀ t ∈ Icc (-1 : ℝ) 1, V' t = (sphericalHarmonic 5 i).starProjection (t • U t)) ∧
      ContinuousOn V' (Icc (-1) 1) ∧ ContinuousOn D' (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt V' ((1 - t ^ 2)⁻¹ • D' t) t := by
  intro V' D'
  obtain ⟨he, cv, cd, dv⟩ := hv i
  have cs : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Icc (-1) 1) :=
    continuousOn_const.sub (continuousOn_id.pow 2)
  refine ⟨fun t ht => ?_, continuousOn_id.smul cv,
    (cs.smul cv).add (continuousOn_id.smul cd), fun t ht => ?_⟩
  · unfold V'
    rw [he t ht, map_smul]
  · have hs : 1 - t ^ 2 ≠ 0 := by
      linarith only [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]
    refine ((hasDerivAt_id' t).smul (dv t ht)).congr_deriv ?_
    unfold D'
    rw [one_smul, smul_add, inv_smul_smul₀ hs, smul_comm t (1 - t ^ 2)⁻¹, add_comm]

/-- The angular-degree-one mass and energy of the axial product. -/
theorem self_wh_one_multiply {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) {V D : ℕ → ℝ → 𝓗}
    (hv : ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, V i t = (sphericalHarmonic 5 i).starProjection (U t)) ∧
      ContinuousOn (V i) (Icc (-1) 1) ∧ ContinuousOn (D i) (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (V i) ((1 - t ^ 2)⁻¹ • D i t) t) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun z : ℝ =>
      (‖(1 - z ^ 2) • V 1 z + z • D 1 z‖ ^ 2 + 5 * ‖z • V 1 z‖ ^ 2) / (1 - z ^ 2)
    ∃ (U' : ℕ → ℝ → 𝓗) (q : ℕ → 𝓛),
      (∀ j, selfCylProfile e ((sphericalHarmonic 6 j).starProjection (sphereMul 6 a φ)) (U' j)) ∧
      (∀ j, q j ∈ sphericalHarmonic 6 j) ∧
      (∀ j, selfCylProfile e (q j) (fun z => (sphericalHarmonic 5 1).starProjection (U' j z))) ∧
      q 0 = 0 ∧ HasSum (fun j => ‖q j‖ ^ 2) (∫ z, ‖z • V 1 z‖ ^ 2 ∂ν) ∧
      Integrable H ν ∧ ∃ S : ℝ, HasSum (fun j => sphericalEigenvalue 6 j * ‖q j‖ ^ 2) S ∧
        (∫ z, H z ∂ν) ≤ S := by
  intro a ν H
  let V' := fun i (t : ℝ) => t • V i t
  let D' := fun i (t : ℝ) => (1 - t ^ 2) • V i t + t • D i t
  obtain ⟨W, p, hw, hp, -, hs⟩ :=
    self_cyl_decompose (V := V') (D := D') (self_cyl_profile_last h)
      (wh_one_multiply_profile hv)
  obtain ⟨hm, hi, he, hb⟩ := hs 1
  have hval : sphericalEigenvalue 5 1 = 5 := by norm_num [sphericalEigenvalue]
  simp only [hval] at hi hb
  exact ⟨W, fun j => p j 1, fun j => (hw j).2, fun j => (hp j 1).1,
    fun j => (hp j 1).2.1, (hp 0 1).2.2 (by decide), hm, hi, _, he.hasSum, hb⟩

end HarmonicMap
