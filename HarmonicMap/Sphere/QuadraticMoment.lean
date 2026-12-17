module

public import HarmonicMap.Analysis.HarmonicLadder
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Sphere.SpectralGap

/-!
# Moments of functions on `S⁵` without harmonics of degree zero and one

`main.tex` lines 602–653 for scalar functions: the bound for `∫ x² g²`, the coupling of `x² v` with
the cubic harmonics of `g`, and the fourth moments of a unit vector. Here `x = ⟨ξ, e⟩`, `|e| = 1`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `‖Π₁ f‖² = (d + 1) |∫ f ξ|²`: the degree-one projection on `L²(S^d)`. -/
theorem norm_sq_proj_one {d : ℕ} (φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ‖(sphericalHarmonic d 1).orthogonalProjectionOnto φ‖ ^ 2
      = ((d : ℝ) + 1) * ‖∫ ξ, φ ξ • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))‖ ^ 2 := by
  sorry

section Scalar

variable {g : EuclideanSpace ℝ (Fin 6) → ℝ}

/-- The weighted tail of the Parseval series of `∫ |∇g|² - 12 ∫ g²`: the eigenvalues of `S⁵` are
`12, 21, 32, 45, 60, …` in degrees `2, 3, 4, 5, 6, …` (`main.tex` lines 616 and 629–630). -/
theorem weighted_tail_le (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) :
    9 * harmonicComponentSq 5 3 g + 20 * harmonicComponentSq 5 4 g
        + 33 * harmonicComponentSq 5 5 g
        + 48 * ((∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
          - harmonicComponentSq 5 2 g - harmonicComponentSq 5 3 g - harmonicComponentSq 5 4 g
          - harmonicComponentSq 5 5 g)
      ≤ (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        - 12 * ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) := by
  sorry

/-- The cubic harmonics cost `λ₃ - λ₂ = 9` and have mass at most `∫ g²` (`main.tex` lines 629 and
647–648). -/
theorem cubicComponent_le (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) :
    9 * harmonicComponentSq 5 3 g
        ≤ (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
          - 12 * ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) ∧
      harmonicComponentSq 5 3 g ≤ ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) := by
  sorry

/-- **The quadratic moment** (`main.tex` lines 614–634): for `g` without harmonics of degree zero
and one,
`∫ x² g² ≤ (23/200) ∫ g² + (89/50) · 6 |∫ x g ξ|² + (1/10) (∫ |∇g|² - 12 ∫ g²)`. -/
theorem sphere_quadratic_moment_le {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2 * g ξ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))
      ≤ 23 / 200 * (∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        + 89 / 50 * (6 * ‖∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ * g ξ)
            • (ξ : EuclideanSpace ℝ (Fin 6)) ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))‖ ^ 2)
        + 1 / 10 * ((∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
          - 12 * ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) := by
  sorry

/-- **The cubic coupling** (`main.tex` lines 636–647): `(∫ x² ⟨ξ, a⟩ g)² ≤ |a|² ‖Π₃ g‖² / 128`,
where `1 / 128 = (3 / 64) / 6`. -/
theorem sphere_cubic_moment_sq_le {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) (a : EuclideanSpace ℝ (Fin 6)) :
    (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2
        * (⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ * g ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) ^ 2
      ≤ 1 / 128 * ‖a‖ ^ 2 * harmonicComponentSq 5 3 g := by
  sorry

/-- The cubic coupling for a direction `a ⊥ e`: the constant is `7 / 1920 = (7 / 320) / 6`
(`main.tex` lines 637–640). -/
theorem sphere_cubic_moment_sq_le_of_orthogonal {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) {a : EuclideanSpace ℝ (Fin 6)}
    (hae : ⟪a, e⟫ = 0) :
    (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2
        * (⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ * g ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) ^ 2
      ≤ 7 / 1920 * ‖a‖ ^ 2 * harmonicComponentSq 5 3 g := by
  sorry

end Scalar

/-- **Fourth moments** (`main.tex` lines 650–653) in every dimension:
`(d + 1) (d + 3) ∫ ⟨ξ, e⟩² ⟨ξ, a⟩² = |a|² + 2 ⟨a, e⟩²` for `|e| = 1`. For `d = 5` this contains
`∫ x⁴ = 1 / 16` and `∫ x² ξ_i² = 1 / 48`. -/
theorem sphere_inner_sq_mul_inner_sq {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    (a : EuclideanSpace ℝ (Fin (d + 1))) :
    ((d : ℝ) + 1) * ((d : ℝ) + 3)
        * ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ‖a‖ ^ 2 + 2 * ⟪a, e⟫ ^ 2 := by
  sorry

/-- Bessel's inequality in degree one: `(d + 1) |∫ f ξ|² ≤ ∫ f²`. -/
theorem sphere_bessel_one {d : ℕ} {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : Continuous f) :
    ((d : ℝ) + 1) * ‖∫ ξ, f ξ • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))‖ ^ 2
      ≤ ∫ ξ, f ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

end HarmonicMap
