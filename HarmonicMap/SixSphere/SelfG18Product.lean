module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.QuadraticClasses

/-!
# A mixed quadratic coefficient as a product integral

III.1.26, `main.tex` lines 10158–10170. Testing the twice-lowered
class against the unit constant moves both coordinate factors onto
that constant. Their product already belongs to degree two.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The mixed slice of the degree-two projection is the squared moment
against the product of the two distinct frame coordinates. -/
theorem self_g_eighteen_product (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6)
    (g : 𝔼 → ℝ) (hg : Continuous fun ξ : 𝕊 => g ξ) :
    let p := harmonicProj 6 2 (fun ξ => g ξ)
    ‖dirStep 6 0 (e (Fin.last 6)) (dirStep 6 1 (e i.castSucc) p)‖ ^ 2 =
      (∫ ξ, ⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), e (Fin.last 6)⟫ * g ξ ∂μ) ^ 2 := by
  intro p
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  have hconst (φ : 𝓛) (hφ : φ ∈ sphericalHarmonic 6 0) : ‖φ‖ ^ 2 = ⟪φ, one⟫ ^ 2 := by
    have hnorm : ‖one‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hone hone]
      simp
    rw [sphericalHarmonic_zero_eq] at hφ
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c • one = φ := Submodule.mem_span_singleton.mp hφ
    rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hnorm, mul_one, mul_one]
  let v := sphereMul 6 (e (Fin.last 6)) one
  have hv : v ∈ sphericalHarmonic 6 1 := (sphereMul_mem_of_zero (e.norm_eq_one _) h₀).1
  let q := sphereMul 6 (e i.castSucc) v
  have hq : ⇑q =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), e (Fin.last 6)⟫ := by
    filter_upwards [coeFn_sphereMul 6 (e i.castSucc) v,
      coeFn_sphereMul 6 (e (Fin.last 6)) one, hone] with ξ h₁ h₂ h₃
    unfold q
    rw [h₁]
    unfold v
    rw [h₂, h₃, mul_one]
  have h₂ : q ∈ sphericalHarmonic 6 2 := by
    obtain ⟨β, hβ, hae, -, -⟩ := exists_quadratic_classes e
    have he : q = β i.castSucc (Fin.last 6) := by
      apply Lp.ext
      filter_upwards [hq, hae i.castSucc (Fin.last 6)] with ξ h₁ h₂
      rw [h₁, h₂, ite_eq_right (Fin.castSucc_lt_last i).ne, sub_zero]
    exact he.symm ▸ hβ i.castSucc (Fin.last 6)
  have hm : MemLp (fun ξ : 𝕊 => g ξ) 2 μ :=
    hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hconst _ (dirStep_mem _ _ _), inner_dirStep_left _ _ _ h₀]
  change ⟪dirStep 6 1 (e i.castSucc) p, v⟫ ^ 2 = _
  rw [inner_dirStep_left _ _ _ hv, real_inner_comm]
  change ⟪q, harmonicProj 6 2 (fun ξ => g ξ)⟫ ^ 2 = _
  rw [harmonicProj_of_ae_eq hm.coeFn_toLp.symm, inner_starProjection_of_mem h₂,
    inner_eq_integral_of_aeeq _ _ hq hm.coeFn_toLp]

end HarmonicMap
