module

public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.Defs.SelfWRWeight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

/-!
# The strong angular terms at degree one

III.5A.1–2 of `main.tex`. The matrix T includes the multiplier size.
The cubic uses one lowering direction W with scalar coefficient √3 a.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The normalized angular quadratic. -/
noncomputable def selfAKTheta (T : 𝕄) (w : 𝔽) : ℝ :=
  Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin T w⟫

/-- Angular degree one in matrix coordinates. -/
noncomputable def selfAKLinear (P : 𝕄) (w : 𝔽) : 𝔽 :=
  Real.sqrt 6 • Matrix.toEuclideanLin P w

/-- The lowering cubic corresponding to a symmetric trace-free matrix. -/
noncomputable def selfAKLower (W : 𝕄) (w : 𝔽) : 𝔽 :=
  (Real.sqrt 3)⁻¹ • ((2 * Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin W w⟫) • w -
    (Real.sqrt 6 * ‖w‖ ^ 2) • Matrix.toEuclideanLin W w)

/-- The projected product before adding a lowering term. -/
noncomputable def selfAKProduct (T P : 𝕄) (η : 𝕋) : 𝔽 :=
  degreePart 5 3 (fun w => selfAKTheta T w • selfAKLinear P w) η

/-- The cubic in (5A.2), with the lowering term written as √3 a times the cubic of W. -/
noncomputable def selfAKCubic (T P W : 𝕄) (a : ℝ) (η : 𝕋) : 𝔽 :=
  selfAKProduct T P η + (Real.sqrt 3 * a) • selfAKLower W η

/-- Angular multiplier minus the cost of its shift for the radially odd mode. -/
noncomputable def selfAKNet (T S N : 𝕄) (h t : ℝ) : ℝ :=
  let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
  (∫ η : 𝕋, selfAKTheta T η * ⟪selfAKLinear P η, selfAKLinear P η⟫ ∂σ) -
    (∫ η, ‖selfAKCubic T P S (-t / 4) η‖ ^ 2 ∂σ) / 155

end HarmonicMap
