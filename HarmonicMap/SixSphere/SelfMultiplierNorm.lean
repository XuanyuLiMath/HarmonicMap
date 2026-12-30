module

public import HarmonicMap.Sphere.CurrentOperator

/-!
# Projection norms from quadratic multiplier pairings

III.2C.2, `main.tex` lines 11285–11305. A quadratic coordinate function
is bounded on the angular sphere. Testing against the projected product
turns its pairing estimate into the corresponding norm estimate.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Multiplication by an angular quadratic form preserves square integrability. -/
theorem self_multiplier_memLp (T : 𝕄) (φ : 𝓛) :
    MemLp (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η) 2 σ := by
  have hT : Continuous (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) :=
    continuous_subtype_val.inner
      ((Matrix.toEuclideanLin T).continuous_of_finiteDimensional.comp continuous_subtype_val)
  have : CompactSpace 𝕋 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have ht : MemLp (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) ⊤ σ :=
    hT.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ht.fun_mul (Lp.memLp φ)

/-- A bound against every degree-`j` field controls the norm of the degree-`j` projection. -/
theorem self_multiplier_norm (T : 𝕄) (φ : 𝓛) (j : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ ψ ∈ sphericalHarmonic 5 j,
      |∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ| ≤
        c * ‖φ‖ * ‖ψ‖) :
    ‖harmonicProj 5 j (fun η => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η)‖ ≤
      c * ‖φ‖ := by
  let f := fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η
  let p := harmonicProj 5 j f
  have hp : p ∈ sphericalHarmonic 5 j := harmonicProj_mem 5 j f
  have hf : MemLp f 2 σ := self_multiplier_memLp T φ
  have he : (sphericalHarmonic 5 j).starProjection (hf.toLp f) = p :=
    (harmonicProj_of_ae_eq hf.coeFn_toLp.symm).symm
  change ‖p‖ ≤ c * ‖φ‖
  rcases (norm_nonneg p).eq_or_lt with hz | hz
  · exact hz.ge.trans (mul_nonneg hc (norm_nonneg φ))
  apply le_of_mul_le_mul_right _ hz
  calc
    ‖p‖ * ‖p‖ = ⟪p, p⟫ := by rw [real_inner_self_eq_norm_sq, sq]
    _ = ⟪hf.toLp f, p⟫ := by
      have hproj := Submodule.inner_starProjection_left_eq_right
        (sphericalHarmonic 5 j) (hf.toLp f) p
      rw [he, Submodule.starProjection_eq_self_iff.mpr hp] at hproj
      exact hproj
    _ = ∫ η, f η * p η ∂σ :=
      inner_eq_integral_of_aeeq _ _ hf.coeFn_toLp Filter.EventuallyEq.rfl
    _ ≤ c * ‖φ‖ * ‖p‖ := (le_abs_self _).trans (h p hp)

end HarmonicMap
