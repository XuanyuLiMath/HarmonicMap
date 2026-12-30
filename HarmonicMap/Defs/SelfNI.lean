module

public import HarmonicMap.Defs.SelfNG

/-!
# Pairings in the six product rows

III.7B.5–7 of `main.tex`. The matrix S belongs to the fixed
shift. The matrices T and N test the varying symmetric and skew
sources. In each row x is the input from the source and y is the
corresponding component of the shift.
-/

open Matrix
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Symmetric test on the raising component in (EV8). -/
noncomputable def selfNIRaise (S T : 𝕄) (x y : 𝔽) : ℝ :=
  (T * Sᵀ).trace * ⟪x, y⟫ / 12 + ⟪toEuclideanLin S x, toEuclideanLin T y⟫ / 6 -
    ⟪toEuclideanLin S y, toEuclideanLin T x⟫ / 24

/-- Symmetric test on the tangential component in (EV8). -/
noncomputable def selfNITangent (S T : 𝕄) (x y : 𝔽) : ℝ :=
  (T * Sᵀ).trace * ⟪x, y⟫ / 24 - ⟪toEuclideanLin S x, toEuclideanLin T y⟫ / 24 -
    ⟪toEuclideanLin S y, toEuclideanLin T x⟫ / 120

/-- Skew test on the tangential component in (EV8). -/
noncomputable def selfNISkew (S N : 𝕄) (x y : 𝔽) : ℝ :=
  ⟪toEuclideanLin S x, toEuclideanLin N y⟫ / 8 -
    ⟪toEuclideanLin S y, toEuclideanLin N x⟫ / 40

/-- The six products of the angular rows at a fixed height. -/
noncomputable def selfNIEval (S : 𝕄) (h : ℝ) (T N : 𝕄)
    (H R A B L D Y J K : 𝔽) : ℝ :=
  h * (Real.sqrt 5 / 6) * ⟪H, Y⟫ +
    (Real.sqrt 120)⁻¹ * ⟪toEuclideanLin T R, Y⟫ + selfNIRaise S T A J +
    selfNITangent S T B K - (Real.sqrt 30)⁻¹ * ⟪toEuclideanLin N L, Y⟫ +
    selfNISkew S N D K

end HarmonicMap
