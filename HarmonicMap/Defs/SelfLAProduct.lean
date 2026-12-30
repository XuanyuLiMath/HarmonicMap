module

public import HarmonicMap.Defs.DirStep
public import HarmonicMap.Defs.SelfMode

/-!
# Degree-two products in the even comparison

III.6A.3 of `main.tex`. Project each coordinate of the product
before contracting it. The third component includes both the symmetric
and the skew inputs of (EC4).
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The unnormalized first harmonic represented by a vector. -/
noncomputable def selfLALinear (a : 𝔽) : 𝓛 :=
  harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), a⟫ : ℝ))

/-- The second harmonic of the quadratic form. -/
noncomputable def selfLAQuadratic (S : 𝕄) : 𝓛 :=
  harmonicProj 5 2 (fun η : 𝕋 => (⟪(η : 𝔽), toEuclideanLin S η⟫ : ℝ))

/-- The product of a normalized linear field with a direction at degree two. -/
noncomputable def selfLAProduct (M : 𝕄) (a : 𝔽) : 𝓑 :=
  fun k => Real.sqrt 6 • dirStep 5 2 a (selfLALinear (WithLp.toLp 2 (M k)))

/-- The normalized cubic coordinate 𝒜. -/
noncomputable def selfLARaise (M : 𝕄) (a : 𝔽) : 𝓛 :=
  (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (selfLAProduct M a k)

/-- The normalized linear coordinate. -/
noncomputable def selfLALower (M : 𝕄) (a : 𝔽) : 𝓛 :=
  (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (selfLAProduct M a k)

/-- The tangential coordinate 𝓑 for symmetric input and 𝒞 for skew input. -/
noncomputable def selfLATangent (M : 𝕄) (a : 𝔽) : 𝓑 :=
  selfLAProduct M a - (selfModeEmbed 2 (selfModeU 2) (selfLARaise M a) +
    selfModeEmbed 2 (selfModeV 2) (selfLALower M a))

end HarmonicMap
