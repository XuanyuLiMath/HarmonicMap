module

public import HarmonicMap.Sphere.CurrentOperator

/-!
# Quadratic multiplication on the angular sphere

III.2C.2, `main.tex` lines 11285–11305. A quadratic coordinate function is bounded on the angular
sphere, so its product with a square-integrable function is square-integrable.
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

end HarmonicMap
