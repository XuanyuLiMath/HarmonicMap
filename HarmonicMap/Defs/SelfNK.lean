module

public import HarmonicMap.Defs.SelfNI
public import HarmonicMap.Defs.SelfNJ

/-!
# The signed products of two input vectors

III.7B.5–7 of `main.tex`. Each block has four ordered
products. The first two triples give the product rows on
b and v, the last two give the signed minimizing coefficients.
-/

open Matrix
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- A block of four scalar products with an angular pairing. -/
noncomputable def selfNKBlock (b v : 𝔽) (f : 𝔽 → 𝔽 → ℝ) (p q x y : 𝓡) : ℝ :=
  selfNJDot p x * f b b + selfNJDot p y * f b v +
    selfNJDot q x * f v b + selfNJDot q y * f v v

/-- The two parts of a lowering product. -/
noncomputable def selfNKLine (S : 𝕄) (b v : 𝔽) (L : 𝔽 →ₗ[ℝ] 𝔽)
    (p q u₁ u₂ v₁ v₂ : 𝓡) : ℝ :=
  selfNKBlock b v (fun x y => ⟪L x, y⟫) p q u₁ u₂ +
    selfNKBlock b v (fun x y => ⟪L x, toEuclideanLin S y⟫) p q v₁ v₂

/-- The six unscaled product rows with their signs and angular factors restored. -/
noncomputable def selfNKForm (S : 𝕄) (b v : 𝔽) (h : ℝ) (T N : 𝕄)
    (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡) (H₁ H₂ R₁ R₂ A₁ A₂ B₁ B₂ L₁ L₂ D₁ D₂ : 𝓡) : ℝ :=
  h * (Real.sqrt 5 / 6) * selfNKLine S b v LinearMap.id H₁ H₂ u₁ u₂ v₁ v₂ +
    (Real.sqrt 120)⁻¹ * selfNKLine S b v (toEuclideanLin T) R₁ R₂ u₁ u₂ v₁ v₂ +
    selfNKBlock b v (selfNIRaise S T) A₁ A₂ j₁ j₂ +
    selfNKBlock b v (selfNITangent S T) B₁ B₂ k₁ k₂ -
    (Real.sqrt 30)⁻¹ * selfNKLine S b v (toEuclideanLin N) L₁ L₂ u₁ u₂ v₁ v₂ +
    selfNKBlock b v (selfNISkew S N) D₁ D₂ k₁ k₂

end HarmonicMap
