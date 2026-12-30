module

public import HarmonicMap.Defs.SixSphereHarmonics
import HarmonicMap.Sphere.Measure

/-!
# The mean bound after averaging over a reflection

III.1.26, `main.tex` lines 10173–10188. Apply the parallelogram law in
each scalar coordinate of the field. The degree-two projection of the
difference uses at most the mass discarded by averaging.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem bessel_frame (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (g : 𝕊 → 𝔼) (G : Fin 7 → 𝓛) (hG : ∀ i, ⇑(G i) =ᵐ[μ] fun ξ => ⟪g ξ, f i⟫) :
    (∫ ξ, ‖g ξ‖ ^ 2 ∂μ) = ∑ i, ‖G i‖ ^ 2 := by
  have hi (i) : ‖G i‖ ^ 2 = ∫ ξ, (G i ξ) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  simp_rw [hi]
  rw [← integral_finsetSum _ fun i _ => (Lp.memLp (G i)).integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hG] with ξ hξ
  simp only [hξ, f.sum_sq_inner_left]

private theorem bessel_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗᵢ[ℝ] E) (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (hT : ∀ v, T (K.starProjection v) = K.starProjection (T v)) (v : E) :
    ‖(2 : ℝ)⁻¹ • (v + T v)‖ ^ 2 +
      ‖(2 : ℝ)⁻¹ • (K.starProjection v - T (K.starProjection v))‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hp := parallelogram_law_with_norm ℝ v (T v)
  rw [T.norm_map] at hp
  have hq := pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le (v - T v)) 2
  rw [hT, ← map_sub]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linarith only [hp, hq]

/-- The mass of the averaged field plus the degree-two mass of the
antisymmetric part is bounded by the original mass. -/
theorem self_g_eighteen_bessel (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (ha : ∀ φ : 𝓛, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(T φ) =ᵐ[μ] fun ξ => g (R ξ))
    (hT : ∀ φ, T ((sphericalHarmonic 6 2).starProjection φ) =
      (sphericalHarmonic 6 2).starProjection (T φ))
    (p : 𝔼 → 𝔼) (hp : Continuous fun ξ : 𝕊 => p ξ) :
    let P := fun i => harmonicProj 6 2 (fun ξ => ⟪p ξ, f i⟫)
    (∫ ξ, ‖(2 : ℝ)⁻¹ • (p ξ + p (R ξ))‖ ^ 2 ∂μ) +
      (∑ i, ‖(2 : ℝ)⁻¹ • (P i - T (P i))‖ ^ 2) ≤ ∫ ξ, ‖p ξ‖ ^ 2 ∂μ := by
  intro P
  have : CompactSpace 𝕊 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hg (i) : MemLp (fun ξ : 𝕊 => ⟪p ξ, f i⟫) 2 μ :=
    (hp.inner (continuous_const (y := f i))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let G := fun i => (hg i).toLp _
  have hG (i) : ⇑(G i) =ᵐ[μ] fun ξ => ⟪p ξ, f i⟫ := (hg i).coeFn_toLp
  have hP (i) : P i = (sphericalHarmonic 6 2).starProjection (G i) := by
    unfold P harmonicProj
    rw [dite_eq_left (hg i)]
  let J := fun i => (2 : ℝ)⁻¹ • (G i + T (G i))
  have hJ (i) : ⇑(J i) =ᵐ[μ] fun ξ => ⟪(2 : ℝ)⁻¹ • (p ξ + p (R ξ)), f i⟫ := by
    unfold J
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (G i + T (G i)), Lp.coeFn_add (G i) (T (G i)),
      hG i, ha (G i) (fun ξ => ⟪p ξ, f i⟫) (hG i)] with ξ h₁ h₂ h₃ h₄
    rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃, h₄, real_inner_smul_left, inner_add_left]
    rfl
  rw [bessel_frame f (fun ξ => (2 : ℝ)⁻¹ • (p ξ + p (R ξ))) J hJ,
    bessel_frame f (fun ξ => p ξ) G hG, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [hP]
  exact bessel_half T _ hT (G i)

end HarmonicMap
