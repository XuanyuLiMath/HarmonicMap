module

public import HarmonicMap.SixSphere.SelfETPoint
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The integrated even first-mode identity

III.5H.1 of `main.tex`. The trace deviation F can be given
by the weak angular correlation. The pole values do not enter
the integral.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Integrated form of (ET) on the signed height measure. -/
theorem self_et_integral (a : 𝔼) (ha : ‖a‖ = 1) {O D : ℝ → 𝕄} (S₀ : 𝕄)
    (h₀ p l R β hB g : ℝ) {F : ℝ → ℝ} (co : ContinuousOn O (Icc (-1) 1))
    (cd : ContinuousOn D (Icc (-1) 1))
    (hf : ∀ z ∈ Icc (-1 : ℝ) 1, selfAKTrace (O z) - h₀ = F z) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let h := fun z => selfAKTrace (O z)
    let H := fun z => h z - h₀
    let S := fun z => selfAKSym (O z)
    let T := fun z => S z - S₀
    let N := fun z => selfAKSkew (O z)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let C₁ := fun z => selfAKEvenBound (T z) (N z) (H z) p (r z)
    let V := fun z => (6.3536 + 1.14 * (1 - z ^ 2)) *
      (‖selfAKSym (D z)‖ ^ 2 + ‖selfAKSkew (D z)‖ ^ 2 + selfAKTrace (D z) ^ 2)
    let P := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
    let C := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - (37 - 10 * p) * l +
      z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    let Y := fun z => ‖T z‖ ^ 2
    let Z := fun z => z ^ 2 * ‖N z‖ ^ 2
    let M := fun z => ‖O z‖ ^ 2 / 6
    let E := fun z => 0.494 * p ^ 2 * Real.sqrt g * ‖P z‖ ^ 2
    let U := fun z => selfETForm (O z) (D z) S₀ h₀ p l R β (hB + 0.494 * p ^ 2 * Real.sqrt g) (r z)
    let J := fun z => (1 - z ^ 2) / selfWRSixW (z ^ 2) * F z ^ 2
    Integrable U ρ ∧ Integrable E ρ ∧
      (∫ z, U z ∂ρ) = (∫ z, V z + C₁ z ∂ρ) + (∫ z, C z * F z ^ 2 ∂ρ) -
        1.04 * Q * (∫ z, F z ^ 2 ∂ρ) - 14 * R * (∫ z, J z ∂ρ) -
        (5 + 4 * β) * (∫ z, Y z ∂ρ) - 2.92 * (∫ z, Z z ∂ρ) -
        hB * (∫ z, M z ∂ρ) - ∫ z, E z ∂ρ := by
  intro ρ h H S T N r C₁ V P C Q Y Z M E U J
  obtain ⟨A, B, L, hA, hB', hL⟩ := self_ak_frame_maps
  have cs : ContinuousOn S (Icc (-1) 1) := by
    unfold S
    rw [← hA]
    exact A.continuous.comp_continuousOn co
  have cn : ContinuousOn N (Icc (-1) 1) := by
    unfold N
    rw [← hB']
    exact B.continuous.comp_continuousOn co
  have ch : ContinuousOn h (Icc (-1) 1) := by
    unfold h
    rw [← hL]
    exact L.continuous.comp_continuousOn co
  have cH : ContinuousOn H (Icc (-1) 1) := ch.sub continuousOn_const
  have cf : ContinuousOn F (Icc (-1) 1) := cH.congr (fun z hz => (hf z hz).symm)
  have ct : ContinuousOn T (Icc (-1) 1) := cs.sub continuousOn_const
  have cr : ContinuousOn r (Icc (-1) 1) := by unfold r; fun_prop
  have cp : ContinuousOn P (Icc (-1) 1) :=
    (cs.add cn).sub ((ch.div_const _).smul continuousOn_const)
  have cv : ContinuousOn V (Icc (-1) 1) := by
    unfold V
    rw [← hA, ← hB', ← hL]
    fun_prop
  have cc : ContinuousOn C₁ (Icc (-1) 1) := by
    unfold C₁ selfAKEvenBound
    dsimp only
    fun_prop
  have cC : ContinuousOn C (Icc (-1) 1) := by
    have he (z : ℝ) (_ : z ∈ Icc (-1 : ℝ) 1) : 1 + r z ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))
    unfold C
    fun_prop (disch := exact he)
  have cj : ContinuousOn J (Icc (-1) 1) := by
    have he (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : selfWRSixW (z ^ 2) ≠ 0 := by
      unfold selfWRSixW
      nlinarith [hz.1, hz.2]
    unfold J
    have cw : ContinuousOn (fun z : ℝ => selfWRSixW (z ^ 2)) (Icc (-1) 1) := by
      unfold selfWRSixW
      fun_prop
    exact (ContinuousOn.div (by fun_prop) cw he).mul (cf.pow 2)
  have iv : Integrable (fun z => V z + C₁ z) ρ := self_pair_integrable a ha (cv.add cc)
  have ic : Integrable (fun z => C z * F z ^ 2) ρ :=
    self_pair_integrable a ha (cC.mul (cf.pow 2))
  have if₀ : Integrable (fun z => 1.04 * Q * F z ^ 2) ρ :=
    (self_pair_integrable a ha (cf.pow 2)).const_mul (1.04 * Q)
  have ij := (self_pair_integrable a ha cj).const_mul (14 * R)
  have iy : Integrable Y ρ := self_pair_integrable a ha (ct.norm.pow 2)
  have iz : Integrable Z ρ := self_pair_integrable a ha (by unfold Z; fun_prop)
  have im : Integrable M ρ := self_pair_integrable a ha (by unfold M; fun_prop)
  have ie : Integrable E ρ := self_pair_integrable a ha (by unfold E; fun_prop)
  have i₁ : Integrable (fun z => V z + C₁ z + C z * F z ^ 2) ρ := iv.add ic
  have i₂ := i₁.sub' if₀
  have i₃ := i₂.sub' ij
  have i₄ := i₃.sub' (iy.const_mul (5 + 4 * β))
  have i₅ := i₄.sub' (iz.const_mul 2.92)
  have i₆ := i₅.sub' (im.const_mul hB)
  have hu : U =ᵐ[ρ] fun z => V z + C₁ z + C z * F z ^ 2 - 1.04 * Q * F z ^ 2 -
      14 * R * J z - (5 + 4 * β) * Y z - 2.92 * Z z - hB * M z - E z := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have hr : r z ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz.le
    unfold J Z
    rw [← hf z ⟨by nlinarith, by nlinarith⟩, ← mul_assoc (2.92 : ℝ)]
    exact self_et_point (O z) (D z) S₀ h₀ p l R β hB g z (r z) hr
  refine ⟨(i₆.sub ie).congr hu.symm, ie, ?_⟩
  rw [integral_congr_ae hu, integral_sub i₆ ie, integral_sub i₅ (im.const_mul _),
    integral_sub i₄ (iz.const_mul _), integral_sub i₃ (iy.const_mul _),
    integral_sub i₂ ij, integral_sub i₁ if₀, integral_add iv ic]
  simp only [integral_const_mul]

end HarmonicMap
