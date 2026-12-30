module

public import HarmonicMap.SixSphere.SelfG18Bessel
public import HarmonicMap.SixSphere.EvenOddPart
public import HarmonicMap.Defs.RoundHarmonics
import HarmonicMap.Sphere.ProjectionParity

/-!
# The centered even part in the mixed mean estimate

III.1.26, `main.tex` lines 10173–10188. Taking the even part preserves
the degree-two projection in each target direction. The constant removed
by centering contributes only to degree zero.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

variable {u : 𝔼 → 𝔼}

/-- Stated once for its uses here and in `SelfG12OffPair`. -/
theorem self_centered_even_two (hu : IsSmoothLink 6 6 u) (a : 𝔼) :
    harmonicProj 6 2 (fun ξ => ⟪evenPart u ξ - sphereAverage u, a⟫) =
      harmonicProj 6 2 (fun ξ => ⟪u ξ, a⟫) := by
  let g := fun ξ : 𝔼 => ⟪u ξ, a⟫
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have he : ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (g ξ + g (-ξ))) {0}ᶜ :=
    contDiffOn_const.mul (hg.add (contDiffOn_homExt_comp_neg hg))
  have hm := memLp_sphere_of_continuousOn_homExt 6 _ he.continuousOn
  have hc : MemLp (fun _ : 𝕊 => ⟪sphereAverage u, a⟫) 2 μ := memLp_const _
  have h : (fun ξ : 𝕊 => ⟪evenPart u ξ - sphereAverage u, a⟫) =
      fun ξ : 𝕊 => 1 * (1 / 2 * (g ξ + g (-ξ))) + (-1) * ⟪sphereAverage u, a⟫ := by
    funext ξ
    rw [inner_sub_left, evenPart, real_inner_smul_left, inner_add_left]
    simp only [g, one_mul, neg_one_mul, sub_eq_add_neg]
  rw [h, harmonicProj_linear_combo 1 (-1) hm.coeFn_toLp.symm hc.coeFn_toLp.symm,
    harmonicProj_evenPart hg, ite_eq_left even_two, harmonicProj_const _ (by norm_num),
    one_smul, smul_zero, add_zero]

/-- The mixed quadratic mass is available after averaging the centered
even part of the link in the distinguished axis. -/
theorem self_g_eighteen_centered (hu : IsSmoothLink 6 6 u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (ha : ∀ φ : 𝓛, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(T φ) =ᵐ[μ] fun ξ => g (R ξ))
    (hT : ∀ φ, T ((sphericalHarmonic 6 2).starProjection φ) =
      (sphericalHarmonic 6 2).starProjection (T φ)) :
    let p := fun ξ => evenPart u ξ - sphereAverage u
    let P := fun i => harmonicProj 6 2 (fun ξ => ⟪u ξ, f i⟫)
    (∫ ξ, ‖(2 : ℝ)⁻¹ • (p ξ + p (R ξ))‖ ^ 2 ∂μ) +
      (∑ i, ‖(2 : ℝ)⁻¹ • (P i - T (P i))‖ ^ 2) ≤ ∫ ξ, ‖p ξ‖ ^ 2 ∂μ := by
  intro p P
  have hp : Continuous fun ξ : 𝕊 => p ξ := (continuous_evenPart_sphere hu).sub continuous_const
  simpa only [p, P, self_centered_even_two hu] using self_g_eighteen_bessel f ha hT p hp

end HarmonicMap
