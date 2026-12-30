module

public import HarmonicMap.SixSphere.SelfG18Weighted

/-!
# Reflection invariance of the first-harmonic length

III.1.26, `main.tex` lines 10158–10178. The normalized length is
unchanged under the reflection in the seventh axis. Its pairing
with a harmonic depends only on the reflection-even projection.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {T : 𝓛 →ₗᵢ[ℝ] 𝓛}

/-- The normalized length is even in the seventh coordinate. -/
theorem self_g_eighteen_length (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫) (ξ : 𝔼) :
    ‖normalizedHarmonic u (R ξ)‖ = ‖normalizedHarmonic u ξ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normSq_normalizedHarmonic_eq hF hs, normSq_normalizedHarmonic_eq hF hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (R ξ), he, real_inner_comm ξ]
  split_ifs <;> simp

/-- The length sees only the reflection-even part of a scalar component. -/
theorem self_g_eighteen_length_pair (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : 𝓛, ∀ f : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => f ξ) →
        ⇑(T φ) =ᵐ[μ] fun ξ => f (R ξ)) (φ : 𝓛) :
    let p := (2 : ℝ)⁻¹ • (φ + T φ)
    (∫ ξ, ‖normalizedHarmonic u ξ‖ * φ ξ ∂μ) =
      ∫ ξ, ‖normalizedHarmonic u ξ‖ * p ξ ∂μ := by
  intro p
  let g := fun ξ : 𝕊 => ‖normalizedHarmonic u ξ‖
  have hg : Continuous g := ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have hmem : MemLp g 2 μ := hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let v := hmem.toLp g
  have hv : ⇑v =ᵐ[μ] g := hmem.coeFn_toLp
  have ht : T v = v := by
    apply Lp.ext
    refine (ha v (fun ξ => ‖normalizedHarmonic u ξ‖) hv).trans ?_
    filter_upwards [hv] with ξ hξ
    exact (self_g_eighteen_length hF hs he ξ).trans hξ.symm
  have hp := T.inner_map_map v φ
  rw [ht] at hp
  have hi (ψ : 𝓛) : (∫ ξ, ‖normalizedHarmonic u ξ‖ * ψ ξ ∂μ) = ⟪v, ψ⟫ :=
    (inner_eq_integral_of_aeeq v ψ hv (Filter.EventuallyEq.rfl)).symm
  rw [hi, hi, real_inner_smul_right, inner_add_right, hp]
  ring

end HarmonicMap
