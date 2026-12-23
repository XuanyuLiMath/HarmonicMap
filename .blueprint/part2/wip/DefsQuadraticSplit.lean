module

public import HarmonicMap.Defs.Sphere
public import HarmonicMap.Defs.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The second-order splitting of a function on `S⁶`

`main.tex` lines 2290–2551 (the test with one omitted column). For a smooth function `y` on the
six-sphere, `QuadraticSplit y β T h` records the decomposition `y = β + ⟨ξ, T ξ⟩ + h`, where `β` is
the mean of `y`, the symmetric trace-free operator `T` captures the part of degree two, and the
remainder `h` is orthogonal to all polynomials of degree at most two. The moment identity
`∫ ⟨ξ, v⟩ ⟨ξ, w⟩ ⟨ξ, T ξ⟩ = (2 / 63) ⟨T v, w⟩` fixes `T` as `(63 / 2)` times the second moment of
`y - β`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `y = β + ⟨ξ, T ξ⟩ + h` on `S⁶`: the mean, the component of degree two `⟨ξ, T ξ⟩`, and a rest
`h` orthogonal to all polynomials of degree at most two.  The operator `T` is symmetric with trace
zero and is fixed by the moment identity `∫ ⟨ξ, v⟩ ⟨ξ, w⟩ ⟨ξ, T ξ⟩ = (2 / 63) ⟨T v, w⟩`. -/
structure QuadraticSplit (y : (𝔼 6) → ℝ) (β : ℝ) (T : (𝔼 6) →L[ℝ] (𝔼 6)) (h : (𝔼 6) → ℝ) :
    Prop where
  /-- The remainder `h` is smooth off the origin, as a degree-0 extension. -/
  smooth : ContDiffOn ℝ ∞ (homExt h) ({0}ᶜ : Set (𝔼 6))
  /-- The pointwise decomposition `y = β + ⟨ξ, T ξ⟩ + h`. -/
  eq : ∀ ξ : 𝔼 6, y ξ = β + ⟪ξ, T ξ⟫ + h ξ
  /-- The fourth-moment identity that fixes the degree-two operator `T`. -/
  moment : ∀ v w : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), T ξ⟫
    ∂(sphereMeasure (𝔼 6)) = 2 / 63 * ⟪T v, w⟫
  /-- `⟨ξ, T ξ⟩` has mean zero: `T` has trace zero. -/
  mean : ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0
  /-- `h` has mean zero. -/
  rest_zero : ∫ ξ, h ξ ∂(sphereMeasure (𝔼 6)) = 0
  /-- `h` is orthogonal to all linear functions. -/
  rest_one : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * h ξ ∂(sphereMeasure (𝔼 6)) = 0
  /-- `h` is orthogonal to all quadratic functions. -/
  rest_two : ∀ v w : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * h ξ ∂(sphereMeasure (𝔼 6)) = 0

end HarmonicMap
