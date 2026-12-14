module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Calculus.GradInner
public import HarmonicMap.Sphere.Green
public import HarmonicMap.Sphere.Measure

/-!
# Algebra of the shifted Jacobi form

`H = Q + h ‖W‖²`: the shift enters linearly (`main.tex` line 287).
-/

open MeasureTheory
open Metric
open scoped ContDiff Laplacian RealInnerProductSpace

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

/-- Polarized expansion of the Jacobi form of a difference (no harmonicity):
`Q(V - K u) = Q(V) + Q(K u) - 2 B(V, K u)`, `B(X, Y) = ∫ (⟨∇X, ∇Y⟩ - |∇u|² ⟪X, Y⟫)`. -/
theorem shiftedJacobiForm_zero_sub_CLM_expand {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (V : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hV : ContDiffOn ℝ ∞ (homExt V) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    shiftedJacobiForm 0 u (fun ξ => V ξ - K (u ξ))
      = shiftedJacobiForm 0 u V + shiftedJacobiForm 0 u (fun ξ => K (u ξ))
        - 2 * ∫ ξ, (gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ξ
                     - gradNormSq (homExt u) ξ * ⟪V ξ, K (u ξ)⟫)
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- The polarized Jacobi form against `K ∘ u` vanishes for every smooth `W` (harmonic `u`):
`∫ (⟨∇W, ∇(K u)⟩ - |∇u|² ⟪W, K u⟫) = 0`. -/
theorem jacobiForm_zero_CLM_bilin_vanish {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∫ ξ, (gradInner (homExt W) (homExt (fun ζ => K (u ζ))) ξ
          - gradNormSq (homExt u) ξ * ⟪W ξ, K (u ξ)⟫)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  sorry

/-- `Q(K ∘ u) = 0` for a constant continuous linear map `K` and a harmonic link `u`. -/
theorem shiftedJacobiForm_zero_CLM_comp_self {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    shiftedJacobiForm 0 u (fun ξ => K (u ξ)) = 0 := by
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
  rw [shiftedJacobiForm_zero_sub_CLM_expand u hu K V hV,
    jacobiForm_zero_CLM_bilin_vanish u hu hharm K V hV,
    shiftedJacobiForm_zero_CLM_comp_self u hu hharm K]
  ring

end HarmonicMap
