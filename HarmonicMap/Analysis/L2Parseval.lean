module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Parseval identities in Hilbert spaces and in `L²`

* For an orthogonal family of complete subspaces whose span is dense, the squared norms of the
  orthogonal projections of `x` sum to `‖x‖²`.
* For `f ∈ L²(μ)` (real valued), `‖toLp f‖² = ∫ ‖f‖² dμ`.

General Hilbert-space infrastructure for the spherical-harmonic Parseval identities.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- `‖toLp f‖² = ∫ ‖f‖²` for a real square-integrable function. -/
theorem norm_sq_toLp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  sorry

/-- Parseval for an orthogonal family of complete subspaces with dense span: the squared norms of
the orthogonal projections sum to `‖x‖²`. -/
theorem hasSum_norm_sq_orthogonalProjectionOnto
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {ι : Type*} (F : ι → Submodule 𝕜 E) [∀ i, CompleteSpace (F i)]
    (hortho : OrthogonalFamily 𝕜 (fun i => F i) (fun i => (F i).subtypeₗᵢ))
    (htotal : (⨆ i, F i).topologicalClosure = ⊤) (x : E) :
    HasSum (fun i => ‖(F i).orthogonalProjectionOnto x‖ ^ 2) (‖x‖ ^ 2) := by
  sorry


/-- Polarized Parseval for an orthogonal family of complete subspaces with dense span:
`⟪x, y⟫ = ∑ᵢ ⟪Πᵢ x, Πᵢ y⟫`. -/
theorem hasSum_inner_orthogonalProjectionOnto
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {ι : Type*} (F : ι → Submodule 𝕜 E) [∀ i, CompleteSpace (F i)]
    (hortho : OrthogonalFamily 𝕜 (fun i => F i) (fun i => (F i).subtypeₗᵢ))
    (htotal : (⨆ i, F i).topologicalClosure = ⊤) (x y : E) :
    HasSum (fun i => inner 𝕜 ((F i).orthogonalProjectionOnto x) ((F i).orthogonalProjectionOnto y))
      (inner 𝕜 x y) := by
  sorry


/-- The `L²` inner product of two classes is the integral of the product of any a.e.
representatives. -/
theorem inner_eq_integral_of_aeeq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) {f g : α → ℝ} (hu : ⇑u =ᵐ[μ] f) (hv : ⇑v =ᵐ[μ] g) :
    inner ℝ u v = ∫ a, f a * g a ∂μ := by
  sorry

end HarmonicMap
