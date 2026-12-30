module

public import HarmonicMap.Defs.DirStep
import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.Sphere.DirStepSums
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Ring

/-!
# Angular degree five is orthogonal to quadratic multiples of angular-one cubics

III.3B.3, `main.tex` lines 12284–12289, in the proof of (RE12).
After two downward steps the test still vanishes under lowering along the
last axis. The linear correction to the cubic profile pairs to zero by degree.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- Only the angular-three part of a cubic can couple to angular degree five. -/
theorem self_odd_strong_zero (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6)
    {U ψ : 𝓛} (hU : U ∈ sphericalHarmonic 6 3)
    (hu : ⇑U =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (hψ : ψ ∈ sphericalHarmonic 6 5) (hz : dirStep 6 4 (e (Fin.last 6)) ψ = 0)
    (p q : Fin 7) : ⟪sphereMul 6 (e p) (sphereMul 6 (e q) U), ψ⟫ = 0 := by
  let a := e (Fin.last 6)
  let R := dirStep 6 3 (e q) (dirStep 6 4 (e p) ψ)
  have hR : R ∈ sphericalHarmonic 6 3 := dirStep_mem _ _ _
  have hzero : dirStep 6 2 a R = 0 := by
    change dirStep 6 4 a ψ = 0 at hz
    unfold R
    rw [dirStep_second_comm (l := 2) a (e q) (dirStep_mem 4 (e p) ψ),
      dirStep_second_comm (l := 3) a (e p) hψ, hz, map_zero, map_zero]
  obtain ⟨w, hw, hae, -⟩ := exists_linear_mem (d := 6) (e i.castSucc)
  have hwR : ⟪w, R⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (by decide : 1 ≠ 3) ⟨w, hw⟩ ⟨R, hR⟩
  let c := Real.sqrt (6237 / 16)
  let v := sphereMul 6 a (sphereMul 6 a w)
  have he : U = c • (v - (1 / 9 : ℝ) • w) := by
    refine Lp.ext ?_
    filter_upwards [hu, Lp.coeFn_smul c (v - (1 / 9 : ℝ) • w),
      Lp.coeFn_sub v ((1 / 9 : ℝ) • w), Lp.coeFn_smul (1 / 9 : ℝ) w,
      coeFn_sphereMul 6 a (sphereMul 6 a w), coeFn_sphereMul 6 a w, hae]
      with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃, Pi.sub_apply, h₄, Pi.smul_apply, smul_eq_mul]
    unfold v
    rw [h₅, h₆, h₇]
    unfold c a
    ring
  have hvR : ⟪v, R⟫ = 0 := by
    unfold v
    rw [self_rotation_lower_pair (j := 1) a a hw hR, hzero, map_zero, inner_zero_right]
  rw [self_rotation_lower_pair (j := 3) (e q) (e p) hU hψ]
  change ⟪U, R⟫ = 0
  rw [he, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hvR, hwR,
    mul_zero, sub_zero, mul_zero]

end HarmonicMap
