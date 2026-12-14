module

public import HarmonicMap.Defs.GradInner
public import HarmonicMap.Defs.Sphere
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.Continuity
public import HarmonicMap.Sphere.Polar

/-!
# Green's identity on the sphere (extrinsic form)

For smooth `f, g` on `S^d`: `∫ ⟨∇f, ∇g⟩ = -∫ ⟨Δf, g⟩` (normalized measure), and its consequence
`∫ Δg = 0`. Calculus is extrinsic: derivatives and Laplacians are those of the degree-0
extensions. The proof integrates by parts on `ℝ^{d+1}` against a radial cutoff `η(‖x‖)` and
separates variables in polar coordinates (`main.tex` `pr:link` method): both sides acquire the
same positive radial factor `∫ r^d r⁻² η(r) dr`.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- Product rule with Euler cancellation: against a degree-0 extension, a radial cutoff factors
out of `gradInner` (the cross term carries `D(homExt f)(x) x = 0`). -/
theorem gradInner_homExt_cutoff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f g : EuclideanSpace ℝ (Fin (d + 1)) → F) (η : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hη : ContDiff ℝ ∞ η) {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) :
    gradInner (homExt f) (fun y => η ‖y‖ • homExt g y) x
      = η ‖x‖ * gradInner (homExt f) (homExt g) x := by
  sorry

/-- Whole-space Green identity on `ℝ^{d+1}` against a radial cutoff supported away from `0`. -/
theorem wholeSpace_green_cutoff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f g : EuclideanSpace ℝ (Fin (d + 1)) → F) (η : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : tsupport η ⊆ Set.Ioi 0) :
    ∫ x, gradInner (homExt f) (fun y => η ‖y‖ • homExt g y) x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      = - ∫ x, ⟪Δ (homExt f) x, η ‖x‖ • homExt g x⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- Green's first identity on `S^d`, polarized and extrinsic. -/
theorem sphere_green_identity (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, gradInner (homExt f) (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = - ∫ ξ, ⟪Δ (homExt f) ξ, g ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- `∫_{S^d} Δ g = 0` for smooth `g` (the closed-manifold divergence identity). -/
theorem sphere_integral_laplacian_zero (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, Δ (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  sorry

end HarmonicMap
