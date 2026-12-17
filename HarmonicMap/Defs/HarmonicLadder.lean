module

public import HarmonicMap.Defs.Harmonics
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplication by a coordinate on spherical harmonics

`main.tex` lines 576–599 compute multiplication by `x = ⟨ξ, e⟩` on `L²(S^d)` in an explicit
orthonormal basis `Y_l`. Only the following structure is used here, in place of the basis: the
operator is symmetric, has norm at most one, maps degree `l` into degrees `l + 1` and `l - 1`, and
satisfies one energy identity on each degree (for `d = 5` this is the recurrence
`(2 l + 6) b_l² - (2 l + 2) b_{l-1}² = 1` of line 594, summed over the basis).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal

@[expose] public section

namespace HarmonicMap

/-- The coordinate `ξ ↦ ⟨ξ, e⟩` is bounded on the sphere. -/
theorem memLp_top_inner_sphere (d : ℕ) (e : EuclideanSpace ℝ (Fin (d + 1))) :
    MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫) ∞
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  refine memLp_top_of_bound
    ((continuous_subtype_val.inner continuous_const).aestronglyMeasurable) ‖e‖
    (Filter.Eventually.of_forall fun ξ => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mem_sphere_zero_iff_norm.mp ξ.2, one_mul]

/-- Multiplication by the coordinate `x = ⟨ξ, e⟩` on `L²(S^d)`. -/
noncomputable def sphereMul (d : ℕ) (e : EuclideanSpace ℝ (Fin (d + 1))) :
    Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) →L[ℝ]
      Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ∞ 2 2
    ((memLp_top_inner_sphere d e).toLp _)

/-- A symmetric contraction `m` that moves the degree of an orthogonal family `H` by one, with the
energy identity `(2 l + d + 1) ‖up φ‖² = ‖φ‖² + (2 l + d - 3) ‖down φ‖²` on degree `l`
(`main.tex` lines 590–598 without the basis). -/
structure HarmonicLadder {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] (d : ℕ)
    (H : ℕ → Submodule ℝ 𝓗) (m : 𝓗 →L[ℝ] 𝓗) : Prop where
  /-- Different degrees are orthogonal. -/
  orthogonal : ∀ i j, i ≠ j → ∀ φ ∈ H i, ∀ ψ ∈ H j, ⟪φ, ψ⟫ = 0
  /-- Multiplication by a real function is symmetric. -/
  symm : ∀ φ ψ, ⟪m φ, ψ⟫ = ⟪φ, m ψ⟫
  /-- `|x| ≤ 1` on the sphere. -/
  norm_le : ∀ φ, ‖m φ‖ ≤ ‖φ‖
  /-- Degree zero. -/
  zero : ∀ φ ∈ H 0, m φ ∈ H 1 ∧ ((d : ℝ) + 1) * ‖m φ‖ ^ 2 = ‖φ‖ ^ 2
  /-- Degree `l + 1`. -/
  succ : ∀ l, ∀ φ ∈ H (l + 1), ∃ p ∈ H (l + 2), ∃ q ∈ H l, m φ = p + q ∧
    (2 * (l : ℝ) + d + 3) * ‖p‖ ^ 2 = ‖φ‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ‖q‖ ^ 2

end HarmonicMap
