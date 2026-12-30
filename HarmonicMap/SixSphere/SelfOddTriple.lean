module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.Sphere.SphereMul
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Sphere.QuadraticMoment
import HarmonicMap.Analysis.L2Parseval

/-!
# Triple moments of a round cubic

III.3B.1 and III.3B.4, `main.tex` lines 12163–12193 and 12372–12422.
Testing the three lowered indices against the unit constant gives the
signed cubic moment. Every linear correction pairs to zero.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- A coordinate is orthogonal to a round cubic. -/
theorem self_odd_linear_zero (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) (i : Fin 7) :
    (∫ ξ, ⟪(ξ : 𝔼), e i⟫ * φ ξ ∂μ) = 0 := by
  obtain ⟨w, hw, hae, -⟩ := exists_linear_mem (d := 6) (e i)
  rw [← inner_eq_integral_of_aeeq w φ hae Filter.EventuallyEq.rfl]
  exact sphericalHarmonic_orthogonalFamily 6 (by decide : 1 ≠ 3) ⟨w, hw⟩ ⟨φ, hφ⟩

/-- Each threefold lowering is the constant represented by the corresponding moment. -/
theorem self_odd_triple (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) (i j k : Fin 7) :
    let z := dirStep 6 0 (e k) (dirStep 6 1 (e j) (dirStep 6 2 (e i) φ))
    let t := ∫ ξ, ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ * ⟪(ξ : 𝔼), e k⟫ * φ ξ ∂μ
    (⇑z =ᵐ[μ] fun _ => t) ∧ ‖z‖ ^ 2 = t ^ 2 := by
  intro z t
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  let v := sphereMul 6 (e k) one
  let p := sphereMul 6 (e j) v
  let q := sphereMul 6 (e i) p
  have hv : v ∈ sphericalHarmonic 6 1 := (sphereMul_mem_of_zero (e.norm_eq_one _) h₀).1
  have hae : ⇑q =ᵐ[μ] fun ξ =>
      ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ * ⟪(ξ : 𝔼), e k⟫ := by
    filter_upwards [coeFn_sphereMul 6 (e i) p, coeFn_sphereMul 6 (e j) v,
      coeFn_sphereMul 6 (e k) one, hone] with ξ h₁ h₂ h₃ h₄
    unfold q
    rw [h₁]
    unfold p
    rw [h₂]
    unfold v
    rw [h₃, h₄, mul_one, mul_assoc]
  have ht : ⟪z, one⟫ = t := by
    calc
      ⟪z, one⟫ = ⟪q, φ⟫ := by
        unfold z q p
        rw [inner_dirStep_left _ _ _ h₀,
          self_rotation_lower_pair (j := 1) _ _ hv hφ, real_inner_comm]
      _ = t := inner_eq_integral_of_aeeq _ _ hae Filter.EventuallyEq.rfl
  have hz : z ∈ sphericalHarmonic 6 0 := dirStep_mem _ _ _
  rw [sphericalHarmonic_zero_eq] at hz
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • one = z := Submodule.mem_span_singleton.mp hz
  have he : ⇑z =ᵐ[μ] fun _ => c := by
    rw [← hc]
    filter_upwards [Lp.coeFn_smul c one, hone] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, mul_one]
  rw [inner_eq_integral_of_aeeq _ _ he hone] at ht
  have hct : c = t := by simpa using ht
  subst c
  refine ⟨he, ?_⟩
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
  simp [sq]

end HarmonicMap
