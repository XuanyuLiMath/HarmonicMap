module

public import HarmonicMap.Defs.Link

/-!
# Algebra of the shifted Jacobi form

`H = Q + h ‖W‖²`: the shift enters linearly (`main.tex` line 287).
-/

open MeasureTheory
open Metric
open scoped ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

/-- `shiftedJacobiForm h u W = shiftedJacobiForm 0 u W + h ∫ ‖W‖²` for smooth `u`, `W`. -/
theorem shiftedJacobiForm_hShift_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U W : E → F} (h : ℝ)
    (hU : ContDiffOn ℝ ∞ (homExt U) ({0}ᶜ : Set E))
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) :
    shiftedJacobiForm h U W = shiftedJacobiForm 0 U W + h * ∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure E) := by
  sorry

/-- For a smooth harmonic link `u` and a constant continuous linear map `K`, on the sphere
`Δ (homExt (K ∘ u)) = -|∇u|² • K u` (`homExt (K ∘ u) = K ∘ homExt u` and the harmonic equation). -/
theorem laplacian_homExt_CLM_comp_link {d k : ℕ} {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] G) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Δ (homExt (fun ζ => K (u ζ))) ξ = -(gradNormSq (homExt u) ξ) • K (u ξ) := by
  sorry

/-- Jacobi-form invariance: for a smooth harmonic link `u`, a constant continuous linear map `K`
and a smooth field `V`, `Q(V - K ∘ u) = Q(V)` (`Q(K u, ·) = 0` since `-Δ(K u) = |∇u|² K u`). -/
theorem shiftedJacobiForm_zero_sub_CLM_comp {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (V : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hV : ContDiffOn ℝ ∞ (homExt V) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    shiftedJacobiForm 0 u (fun ξ => V ξ - K (u ξ)) = shiftedJacobiForm 0 u V := by
  sorry

end HarmonicMap
