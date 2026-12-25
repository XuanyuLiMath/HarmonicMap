module

public import P2.DefsQuadraticSplit
public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.Calculus.HomExt

/-!
# TEMPORARY STUB for the `QuadraticSplit` facts B3 and B8 used by `MeanOfHeight`.

These two statements are provided by the B prover's `Sphere/QuadraticPart.lean` (P2 name
`QuadraticPart`).  They are stubbed here with `sorry` only so that `MeanOfHeight` can be developed
and type-checked before that file lands; the import is to be replaced by `P2.QuadraticPart` once it
exists.  DO NOT ship this file.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}

/-- B3: `T` is symmetric. -/
theorem QuadraticSplit.symm (hs : QuadraticSplit y β T h) (v w : 𝔼 6) : ⟪T v, w⟫ = ⟪v, T w⟫ := by
  have h1 := hs.moment v w
  have h2 := hs.moment w v
  have he : (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  rw [h1, h2] at he
  have hc := real_inner_comm v (T w)
  linarith [he, hc]

/-- B3: `∫ ⟨ξ, T ξ⟩² = (2/63) ∑ᵢ ‖T eᵢ‖²`. -/
theorem QuadraticSplit.integral_quadratic_sq {ι : Type*} [Fintype ι] (hs : QuadraticSplit y β T h)
    (e : OrthonormalBasis ι ℝ (𝔼 6)) :
    ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) = 2 / 63 * ∑ i, ‖T (e i)‖ ^ 2 := sorry

/-- B8: the cubic pairing bound for `g` with no degree-one moment. -/
theorem QuadraticSplit.sq_integral_cubic_le (hs : QuadraticSplit y β T h) {g : (𝔼 6) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set (𝔼 6)))
    (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ • g ξ ∂(sphereMeasure (𝔼 6)) = 0) (v : 𝔼 6) :
    (∫ ξ, g ξ * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ harmonicComponentSq 6 3 g
        * ((‖v‖ ^ 2 * (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + 4 / 81 * ‖T v‖ ^ 2) / 11) := sorry

/-- B6: smoothness of the extended quadratic form `⟨ξ, T ξ⟩` off the origin. -/
theorem contDiffOn_homExt_quadratic (T : (𝔼 6) →L[ℝ] 𝔼 6) :
    ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 6 => (⟪ζ, T ζ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
  contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ T.contDiff).contDiffOn

/-- B6: the derivative of the extended quadratic form on the sphere. -/
theorem fderiv_homExt_quadratic {T : (𝔼 6) →L[ℝ] 𝔼 6} (hT : ∀ v w : 𝔼 6, ⟪T v, w⟫ = ⟪v, T w⟫)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) (v : 𝔼 6) :
    fderiv ℝ (homExt fun ζ : 𝔼 6 => (⟪ζ, T ζ⟫ : ℝ)) ξ v
      = 2 * ⟪ξ, T v⟫ - 2 * ⟪ξ, v⟫ * ⟪ξ, T ξ⟫ := sorry

end HarmonicMap
