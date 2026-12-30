module

public import HarmonicMap.Defs.SelfLAProduct
public import HarmonicMap.Defs.SelfAK

/-!
# Pairings with the three components of the quadratic mode

III.6A.5 of `main.tex`. These scalar pairings apply both to the
quadratic itself and to its weighted radial derivative. The tangential
test annihilates the other two components of its argument.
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

/-- The normalized linear field with coefficient M. -/
noncomputable def selfLBField (M : 𝕄) : 𝓑 :=
  fun k => Real.sqrt 6 • selfLALinear (WithLp.toLp 2 (M k))

/-- The lowering cubic of a symmetric trace-free coefficient. -/
noncomputable def selfLBCubic (M : 𝕄) : 𝓑 :=
  fun k => harmonicProj 5 3 (fun η : 𝕋 => selfAKLower M η k)

/-- The raising coordinate of a degree-two field. -/
noncomputable def selfLBUpper (y : 𝓑) : 𝓛 :=
  (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (y k)

/-- The lowering coordinate of a degree-two field. -/
noncomputable def selfLBLower (y : 𝓑) : 𝓛 :=
  (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (y k)

/-- Testing the raising component against 𝒜. -/
noncomputable def selfLBA (M : 𝕄) (a : 𝔽) (y : 𝓑) : ℝ :=
  ⟪selfLARaise M a, selfLBUpper y⟫

/-- Testing the tangential component against 𝓑 or 𝒞. -/
noncomputable def selfLBB (M : 𝕄) (a : 𝔽) (y : 𝓑) : ℝ :=
  ∑ k, ⟪selfLATangent M a k, y k⟫

/-- Testing the lowering component against the linear coordinate of a product. -/
noncomputable def selfLBL (M : 𝕄) (a : 𝔽) (y : 𝓑) : ℝ :=
  ⟪selfLALower M a, selfLBLower y⟫

/-- Testing the lowering component against an arbitrary vector. -/
noncomputable def selfLBY (a : 𝔽) (y : 𝓑) : ℝ :=
  ⟪Real.sqrt 6 • selfLALinear a, selfLBLower y⟫

end HarmonicMap
