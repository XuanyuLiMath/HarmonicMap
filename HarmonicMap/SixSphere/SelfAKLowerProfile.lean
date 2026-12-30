module

public import HarmonicMap.Defs.SelfAngularL2
public import HarmonicMap.SixSphere.SelfAngularL2Matrix
public import HarmonicMap.SixSphere.SelfAKLowerRecover
public import HarmonicMap.SixSphere.SelfAKLowerContinuity

/-!
# Continuity of the lowering projection

III.5A.1 of `main.tex`. The contraction fixes the lowering matrix even when the matrix
was first obtained from an orthogonality relation.
-/

open MeasureTheory Metric Matrix Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

/-- Orthogonality at every height determines a continuous family of lowering matrices. -/
theorem self_ak_lower_profile {F : ℝ → 𝔽 → 𝔽} {Y : ℝ → 𝕄}
    (hF : ∀ t ∈ Icc (-1 : ℝ) 1, Continuous (fun η : 𝕋 => F t η))
    (hp : ContinuousOn (fun t i => harmonicProj 5 3 (fun η : 𝕋 => F t η i)) (Icc (-1) 1))
    (hs : ∀ t ∈ Icc (-1) 1, (Y t)ᵀ = Y t)
    (ht : ∀ t ∈ Icc (-1) 1, (Y t).trace = 0)
    (hr : ∀ t ∈ Icc (-1) 1, ∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
      (∫ η : 𝕋, ⟪degreePart 5 3 (F t) η - selfAKLower (Y t) η, selfAKLower U η⟫ ∂σ) = 0) :
    ContinuousOn Y (Icc (-1) 1) :=
  self_ak_lower_continuity hp hs ht fun t h =>
    self_ak_lower_recover (F t) (hF t h) (Y t) (hs t h) (ht t h) (hr t h)

/-- The multiplier applied to the first angular field is continuous on the ambient space. -/
theorem self_ak_product_field (T P : 𝕄) :
    Continuous (fun w : 𝔽 => selfAKTheta T w • selfAKLinear P w) := by
  have cL (X : 𝕄) : Continuous (Matrix.toEuclideanLin X) :=
    (Matrix.toEuclideanLin X).continuous_of_finiteDimensional
  exact ((self_axes_tests_continuous T).2).smul ((continuous_const (y := Real.sqrt 6)).smul (cL P))

end HarmonicMap
