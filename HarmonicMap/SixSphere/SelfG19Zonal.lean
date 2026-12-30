module

public import HarmonicMap.Sphere.DirStep
public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics
import HarmonicMap.Sphere.QuadraticClasses
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Sphere.Measure

/-!
# The zonal component of the diagonal quadratic slices

III.1.25 and III.1.27, `main.tex` lines 9948–9963 and 10303–10329.
The constant in the square of a coordinate is orthogonal to the
degree-two input. The remaining centered product gives the zonal moment.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem zonal_slice (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 7)
    (g : 𝕊 → ℝ) (hg : Continuous g) :
    let p := harmonicProj 6 2 g
    ‖dirStep 6 0 (e i) (dirStep 6 1 (e i) p)‖ ^ 2 =
      (∫ ξ, (⟪(ξ : 𝔼), e i⟫ ^ 2 - 1 / 7) * g ξ ∂μ) ^ 2 := by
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
  let v := sphereMul 6 (e i) one
  have hv : v ∈ sphericalHarmonic 6 1 := (sphereMul_mem_of_zero (e.norm_eq_one i) h₀).1
  let q := sphereMul 6 (e i) v - (1 / 7 : ℝ) • one
  have hq : ⇑q =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫ ^ 2 - 1 / 7 := by
    filter_upwards [Lp.coeFn_sub (sphereMul 6 (e i) v) ((1 / 7 : ℝ) • one),
      Lp.coeFn_smul (1 / 7 : ℝ) one, coeFn_sphereMul 6 (e i) v,
      coeFn_sphereMul 6 (e i) one, hone] with ξ h₁ h₂ h₃ h₄ h₅
    unfold q
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃]
    unfold v
    rw [h₄, h₅, mul_one, mul_one, sq]
  have h₂ : q ∈ sphericalHarmonic 6 2 := by
    obtain ⟨β, hβ, hae, -, -⟩ := exists_quadratic_classes e
    have he : q = β i i := by
      apply Lp.ext
      filter_upwards [hq, hae i i] with ξ h₁ h₂
      rw [h₁, h₂, ite_eq_left rfl, sq]
    exact he.symm ▸ hβ i i
  have hperp : ⟪one, p⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (by decide : 0 ≠ 2) ⟨one, h₀⟩ ⟨p, harmonicProj_mem 6 2 g⟩
  have he : ⟪sphereMul 6 (e i) v, p⟫ = ⟪q, p⟫ := by
    unfold q
    rw [inner_sub_left, real_inner_smul_left, hperp, mul_zero, sub_zero]
  have hm : MemLp g 2 μ := hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hconst _ (dirStep_mem _ _ _), inner_dirStep_left _ _ _ h₀]
  change ⟪dirStep 6 1 (e i) p, v⟫ ^ 2 = _
  rw [inner_dirStep_left _ _ _ hv, real_inner_comm, he]
  unfold p
  rw [harmonicProj_of_ae_eq hm.coeFn_toLp.symm, inner_starProjection_of_mem h₂,
    inner_eq_integral_of_aeeq _ _ hq hm.coeFn_toLp]

/-- The zonal mass is the last diagonal slice in the normalization of (G19). -/
theorem self_g_nineteen_zonal {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    3 / 16 * ‖b‖ ^ 2 = 63 / 2 * (7 / 6 * ∑ α,
      ‖dirStep 6 0 (e (Fin.last 6))
        (dirStep 6 1 (e (Fin.last 6)) (componentClass 2 u α))‖ ^ 2) := by
  intro b
  let q := fun ξ : 𝕊 => (⟪(ξ : 𝔼), e (Fin.last 6)⟫ : ℝ) ^ 2 - 1 / 7
  have hc : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hq : Continuous q :=
    ((continuous_subtype_val.inner continuous_const).pow 2).sub continuous_const
  have hi : Integrable (fun ξ : 𝕊 => q ξ • u ξ) μ :=
    integrable_sphere_of_continuous 6 _ (hq.smul hc)
  have hsum : ‖∫ ξ, q ξ • u ξ ∂μ‖ ^ 2 =
      ∑ α, ‖dirStep 6 0 (e (Fin.last 6))
        (dirStep 6 1 (e (Fin.last 6)) (componentClass 2 u α))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα : Continuous fun ξ : 𝕊 => u ξ α := (EuclideanSpace.proj α).continuous.comp hc
    have he : (∫ ξ, q ξ • u ξ ∂μ) α = ∫ ξ, q ξ * u ξ α ∂μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm hi).symm
    rw [he]
    exact (zonal_slice e (Fin.last 6) _ hα).symm
  change 3 / 16 * ‖(14 : ℝ) • (∫ ξ, q ξ • u ξ ∂μ)‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsum]
  ring

end HarmonicMap
