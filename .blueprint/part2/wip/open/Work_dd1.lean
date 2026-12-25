module

public import P2.QuadraticClasses
public import P2.QuadraticLadder
public import HarmonicMap.Sphere.HarmonicPoly
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Sphere.CurrentOperator

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- D1. The degree-one part of a link is a.e. its first harmonic `A ξ`. -/
theorem harmonicPart_one_ae (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    harmonicPart u 1 =ᵐ[sphereMeasure (𝔼 6)] fun ξ => firstHarmonic u (ξ : 𝔼 6) := by
  have hcoord : ∀ α, ContDiffOn ℝ ∞ (homExt fun ξ => u ξ α) {0}ᶜ := fun α =>
    contDiffOn_homExt_CLM_comp (EuclideanSpace.proj α) hu
  have key : ∀ α, harmonicProj 6 1 (fun ξ => u ξ α)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => firstHarmonic u (ξ : 𝔼 6) α := by
    intro α
    obtain ⟨P, hPhom, hPharm, hPae⟩ :=
      exists_harmonicPoly_of_mem (harmonicProj_mem 6 1 (fun ξ => u ξ α))
    obtain ⟨a, ha⟩ := evalPoly_homogeneous_one_linear 6 P hPhom
    have hUα : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α) 2 (sphereMeasure (𝔼 6)) :=
      memLp_sphere_of_continuousOn_homExt 6 (fun ξ => u ξ α) (hcoord α).continuousOn
    have hβae : harmonicProj 6 1 (fun ξ => u ξ α)
        =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), a⟫ := by
      filter_upwards [hPae] with ξ h; rw [h, ha]
    have hpstar : harmonicProj 6 1 (fun ξ => u ξ α)
        = (sphericalHarmonic 6 1).starProjection (hUα.toLp _) :=
      harmonicProj_of_ae_eq hUα.coeFn_toLp.symm
    have hcoef : ∀ c : 𝔼 6, ⟪c, a⟫ = firstHarmonic u c α := by
      intro c
      obtain ⟨ℓ, hℓmem, hℓae, -⟩ := exists_linear_mem (d := 6) c
      have h1 : ⟪ℓ, harmonicProj 6 1 (fun ξ => u ξ α)⟫ = ⟪c, a⟫ / 7 := by
        rw [inner_eq_integral_of_aeeq ℓ (harmonicProj 6 1 _) hℓae hβae, sphere_inner_moment]
        norm_num
      have h2 : ⟪ℓ, harmonicProj 6 1 (fun ξ => u ξ α)⟫ = firstHarmonic u c α / 7 := by
        rw [hpstar, inner_starProjection_of_mem hℓmem,
          inner_eq_integral_of_aeeq ℓ (hUα.toLp _) hℓae hUα.coeFn_toLp]
        have hb := sphere_integral_inner_mul_inner hu c (EuclideanSpace.single α 1)
        simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hb
        rw [hb]; norm_num
      have := h1.symm.trans h2
      linarith [this]
    filter_upwards [hβae] with ξ h
    rw [h, hcoef ξ]
  filter_upwards [MeasureTheory.ae_all_iff.mpr key] with ξ h
  ext α
  exact h α

end HarmonicMap
