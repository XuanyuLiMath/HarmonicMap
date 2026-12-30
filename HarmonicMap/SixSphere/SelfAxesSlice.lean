module

public import HarmonicMap.SixSphere.SelfAxesCoordinate
import Mathlib.Tactic.Linarith

/-!
# The angular constraint associated with the six strong axes

III.2B.3, `main.tex` lines 11154–11178. Pair the pointwise length
identity with the quadratic coordinate, then split the contraction
into its degree-one and degree-three vector contributions.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The second line of (AX5) before radial averaging. -/
theorem self_axes_slice {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η)
    (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (N : 𝔽 → ℝ)
    (hn : ∀ η : 𝕋, ⟪(η : 𝔽), b η⟫ + N η / 2 = 0) :
    let M := Matrix.of (fun i j : Fin 6 => 6 * ∫ η, b η i * (η : 𝔽) j ∂σ)
    let t := M.trace / 6
    let K := M - t • (1 : 𝕄)
    let S := (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, L w⟫
    (∑ i, ∑ j, T i j * S i j) + Real.sqrt 3 * (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) +
      (∫ η : 𝕋, θ η * N η ∂σ) = 0 := by
  intro M t K S L H θ
  have he : 2 * (∫ η : 𝕋, θ η * ⟪(η : 𝔽), b η⟫ ∂σ) =
      (∑ i, ∑ j, T i j * S i j) + Real.sqrt 3 * (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) :=
    (self_axes_coordinate hb T hs ht).2.2
  rw [← he, ← integral_const_mul, ← eq_neg_iff_add_eq_zero, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  dsimp only
  linarith only [congrArg (fun x => θ η * x) (hn η)]

end HarmonicMap
