module

public import HarmonicMap.Defs.HarmonicLadder
public import HarmonicMap.Defs.SixSphereHarmonics

/-!
# The operator `𝒯` of (E.A4)

`main.tex` lines 2696–2712, for every `d`; used again near lines 4470 and 5249 (Part III). For a
field `U : S^d → ℝ^{d+1}` the paper sets `(𝒯 U)_i = ∑_b (ξ_i ∂_b - ξ_b ∂_i) U_b`. The rotations
`ξ_i ∂_b - ξ_b ∂_i` are tangent to the sphere, so they may be applied to the degree-`0` extension.

`degreeCurrent d j U` is the contribution of degree `j` to `∫ U · 𝒯 U`. The paper describes it by
the eigenvalues `j + d - 1, -j, 1` of `𝒯`. The definition here is the formula
`‖U_j‖² + (2j + d - 3) ‖Π_{j-1}(ξ · U_j)‖² - (2j + d + 1) ‖Π_{j+1}(ξ · U_j)‖²`,
which the paper derives from them at line 3232 for `d = 6`. `hasSum_degreeCurrent` states that these
numbers sum to `∫ U · 𝒯 U`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d : ℕ}

/-- `(ξ_i ∂_b - ξ_b ∂_i) g`, the derivative of a function `g` on the sphere along a rotation. -/
noncomputable def angularDeriv (i b : Fin (d + 1)) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ξ i * fderiv ℝ (homExt g) ξ (EuclideanSpace.single b 1)
    - ξ b * fderiv ℝ (homExt g) ξ (EuclideanSpace.single i 1)

/-- The operator `(𝒯 U)_i = ∑_b (ξ_i ∂_b - ξ_b ∂_i) U_b` of (E.A4). -/
noncomputable def currentOperator
    (U : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i => ∑ b, angularDeriv i b (fun ζ => U ζ b) ξ

/-- `U_j = Π_j U`, coordinate by coordinate. -/
noncomputable def degreePart (d j : ℕ)
    (U : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → EuclideanSpace ℝ (Fin (d + 1)) :=
  fun ξ => WithLp.toLp 2 fun i => harmonicProj d j (fun η => U η i) ξ

/-- The degree-`j` contribution to `∫ U · 𝒯 U`:
`‖U_j‖² + (2j + d - 3) ‖Π_{j-1}(ξ · U_j)‖² - (2j + d + 1) ‖Π_{j+1}(ξ · U_j)‖²`. -/
noncomputable def degreeCurrent (d j : ℕ)
    (U : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (∑ i, harmonicComponentSq d j fun ξ => U ξ i)
    + (if j = 0 then 0 else (2 * (j : ℝ) + d - 3) * ‖harmonicProj d (j - 1) fun ξ =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), degreePart d j U ξ⟫‖ ^ 2)
    - (2 * (j : ℝ) + d + 1) * ‖harmonicProj d (j + 1) fun ξ =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), degreePart d j U ξ⟫‖ ^ 2

/-- The operator `φ ↦ Π_j(ξ_b φ)` on `L²(S^d)`. -/
noncomputable def degreeStep (d j : ℕ) (b : Fin (d + 1)) :
    Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) →L[ℝ]
      Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
  (sphericalHarmonic d j).starProjection ∘L sphereMul d (EuclideanSpace.single b 1)

end HarmonicMap
