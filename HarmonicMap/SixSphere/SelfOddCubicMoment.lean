module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.Sphere.SphereMul
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Analysis.L2Parseval

/-!
# The signed cubic moment in a strong direction

III.3B, `main.tex` lines 12163–12193 and 12309–12345. Pair the three
downward steps with the unit constant. The linear correction in the
angular-one profile is orthogonal to the cubic input.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem odd_cubic_constant {z one : 𝓛} (hz : z ∈ sphericalHarmonic 6 0)
    (hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ)) {t : ℝ} (ht : ⟪z, one⟫ = t) :
    (⇑z =ᵐ[μ] fun _ => t) ∧ ‖z‖ ^ 2 = t ^ 2 := by
  obtain ⟨P, hP, -, hae⟩ := exists_harmonicPoly_of_mem hz
  obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const 6 P hP
  have he : ⇑z =ᵐ[μ] fun _ => c :=
    hae.trans (Filter.Eventually.of_forall fun ξ => hc ξ)
  rw [inner_eq_integral_of_aeeq _ _ he hone] at ht
  have hct : c = t := by simpa using ht
  subst c
  refine ⟨he, ?_⟩
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
  simp [sq]

/-- The slice with two seventh indices is the constant signed angular-one moment. -/
theorem self_odd_cubic_moment (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) :
    let z := dirStep 6 0 (e (Fin.last 6))
      (dirStep 6 1 (e (Fin.last 6)) (dirStep 6 2 (e i.castSucc) φ))
    let t := ∫ ξ, ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9) * φ ξ ∂μ
    (⇑z =ᵐ[μ] fun _ => t) ∧ ‖z‖ ^ 2 = t ^ 2 := by
  intro z t
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  let v := sphereMul 6 (e (Fin.last 6)) one
  let w := sphereMul 6 (e i.castSucc) one
  let p := sphereMul 6 (e (Fin.last 6)) v
  let q := sphereMul 6 (e i.castSucc) p
  have hv : v ∈ sphericalHarmonic 6 1 := (sphereMul_mem_of_zero (e.norm_eq_one _) h₀).1
  have hw : w ∈ sphericalHarmonic 6 1 := (sphereMul_mem_of_zero (e.norm_eq_one _) h₀).1
  have hperp : ⟪w, φ⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (by decide : 1 ≠ 3) ⟨w, hw⟩ ⟨φ, hφ⟩
  have hae : ⇑(q - (1 / 9 : ℝ) • w) =ᵐ[μ] fun ξ =>
      ⟪(ξ : 𝔼), e i.castSucc⟫ * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9) := by
    filter_upwards [Lp.coeFn_sub q ((1 / 9 : ℝ) • w), Lp.coeFn_smul (1 / 9 : ℝ) w,
      coeFn_sphereMul 6 (e i.castSucc) p, coeFn_sphereMul 6 (e (Fin.last 6)) v,
      coeFn_sphereMul 6 (e (Fin.last 6)) one, coeFn_sphereMul 6 (e i.castSucc) one,
      hone] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul]
    unfold q w
    rw [h₃, h₆]
    unfold p
    rw [h₄]
    unfold v
    rw [h₅, h₇]
    ring
  refine odd_cubic_constant (z := z) (dirStep_mem _ _ _) hone ?_
  calc
    ⟪z, one⟫ = ⟪q, φ⟫ := by
      unfold z q p
      rw [inner_dirStep_left _ _ _ h₀,
        self_rotation_lower_pair (j := 1) _ _ hv hφ, real_inner_comm]
    _ = ⟪q - (1 / 9 : ℝ) • w, φ⟫ := by
      rw [inner_sub_left, real_inner_smul_left, hperp, mul_zero, sub_zero]
    _ = t := inner_eq_integral_of_aeeq _ _ hae Filter.EventuallyEq.rfl

end HarmonicMap
