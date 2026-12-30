module

public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.Sphere.OddTestFunction
import HarmonicMap.Sphere.SphereMul

/-!
# Coordinate multiplication on angular profiles

III.2A.1 and III.4E.3, `main.tex` lines 10425–10468 and 15336–15350.
The last coordinate multiplies each slice by its height. A horizontal
coordinate multiplies by the radius times its angular coordinate.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Multiplication by the axial coordinate acts by the signed height. -/
theorem self_cyl_profile_last {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) :
    selfCylProfile e (sphereMul 6 (e (Fin.last 6)) φ) (fun z => z • U z) := by
  dsimp only [selfCylProfile] at h ⊢
  obtain ⟨f, hf, hφ, hU⟩ := h
  obtain ⟨B, _, hB, _, _, _, _, hz, _⟩ := self_angular_coordinates e
  refine ⟨fun ξ => ⟪ξ, e (Fin.last 6)⟫ * f ξ,
    (contDiffOn_homExt_inner_left _).mul hf, ?_, fun z ht => ?_⟩
  · filter_upwards [coeFn_sphereMul 6 (e (Fin.last 6)) φ, hφ] with ξ h₁ h₂
    rw [h₁, h₂]
  · filter_upwards [Lp.coeFn_smul z (U z), hU z ht] with η h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, ← hB, hz]

/-- Multiplication by a horizontal coordinate acts by the scaled angular multiplier. -/
theorem self_cyl_profile_succ {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (i : Fin 6) :
    selfCylProfile e (sphereMul 6 (e i.castSucc) φ)
      (fun z : ℝ => Real.sqrt (1 - z ^ 2) • sphereMul 5 (EuclideanSpace.basisFun (Fin 6) ℝ i)
        (U z)) := by
  dsimp only [selfCylProfile] at h ⊢
  obtain ⟨f, hf, hφ, hU⟩ := h
  obtain ⟨B, P, hB, _, hP, _, hi, _, _⟩ := self_angular_coordinates e
  refine ⟨fun ξ => ⟪ξ, e i.castSucc⟫ * f ξ,
    (contDiffOn_homExt_inner_left _).mul hf, ?_, fun z ht => ?_⟩
  · filter_upwards [coeFn_sphereMul 6 (e i.castSucc) φ, hφ] with ξ h₁ h₂
    rw [h₁, h₂]
  · let d := EuclideanSpace.basisFun (Fin 6) ℝ i
    filter_upwards [Lp.coeFn_smul (Real.sqrt (1 - z ^ 2)) (sphereMul 5 d (U z)),
      coeFn_sphereMul 5 d (U z), hU z ht] with η h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃, ← hB, ← hP, hi]
    simp only [d, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, PiLp.smul_apply, smul_eq_mul, mul_assoc]

end HarmonicMap
