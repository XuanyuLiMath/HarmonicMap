module

public import HarmonicMap.Sphere.DirStepSums
import HarmonicMap.Analysis.BandOperator
import HarmonicMap.Sphere.LadderPolar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Raising a strong quadratic in the last direction

III.3C.4, `main.tex` lines 12717–12763. When lowering in the last
direction vanishes, multiplication in that direction gives a pure cubic.
The polarized ladder computes its lowering along an orthogonal axis.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Stated once for its uses here and in `SelfEvenCross`. -/
theorem self_even_strong_pair_common (a b : 𝔼) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2) :
    11 * ⟪sphereMul 6 a φ, sphereMul 6 b ψ⟫ =
      ⟪a, b⟫ * ⟪φ, ψ⟫ + 9 *
        (⟪dirStep 6 1 a φ, dirStep 6 1 b ψ⟫ + ⟪dirStep 6 1 b φ, dirStep 6 1 a ψ⟫) := by
  have h := ladder_split_polar (d := 6) (H := sphericalHarmonic 6) (m := sphereMul 6)
    sphereMul_add sphereMul_smul (fun x hx => sphere_harmonicLadder hx) 1 a b hφ hψ
  have hp : 11 * (⟪dirStep 6 3 a φ, dirStep 6 3 b ψ⟫ + ⟪dirStep 6 3 b φ, dirStep 6 3 a ψ⟫) =
      2 * (⟪a, b⟫ * ⟪φ, ψ⟫) + 7 *
        (⟪dirStep 6 1 a φ, dirStep 6 1 b ψ⟫ + ⟪dirStep 6 1 b φ, dirStep 6 1 a ψ⟫) := by
    norm_num at h
    exact h
  have h₁ := inner_sphereMul_dirStep (l := 1) a b hφ hψ
  have h₂ := inner_sphereMul_dirStep (l := 1) b a hφ hψ
  rw [inner_sphereMul_comm] at h₂
  linarith only [hp, h₁, h₂]

/-- Raising along a missing axis intertwines orthogonal lowering with the factor 9/11. -/
theorem self_even_strong_lift (a b : 𝔼) (ha : ‖a‖ = 1) (hab : ⟪a, b⟫ = (0 : ℝ))
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hz : dirStep 6 1 a φ = 0) :
    sphereMul 6 a φ ∈ sphericalHarmonic 6 3 ∧
      dirStep 6 0 a (dirStep 6 1 b φ) = 0 ∧
      dirStep 6 2 b (sphereMul 6 a φ) = (9 / 11 : ℝ) • sphereMul 6 a (dirStep 6 1 b φ) := by
  have h₀ : dirStep 6 0 a (dirStep 6 1 b φ) = 0 := by
    rw [dirStep_second_comm (l := 0) a b hφ, hz, map_zero]
  refine ⟨?_, h₀, ?_⟩
  · rw [(sphereMul_eq_dirStep_add (l := 1) a hφ).1, hz, add_zero]
    exact dirStep_mem _ _ _
  have ht := dirStep_mem (d := 6) 1 b φ
  have h₂ : sphereMul 6 a (dirStep 6 1 b φ) ∈ sphericalHarmonic 6 2 := by
    rw [(sphereMul_eq_dirStep_add (l := 0) a ht).1, h₀, add_zero]
    exact dirStep_mem _ _ _
  have hp (ψ : 𝓛) (hψ : ψ ∈ sphericalHarmonic 6 2) :
      ⟪dirStep 6 2 b (sphereMul 6 a φ) - (9 / 11 : ℝ) • sphereMul 6 a (dirStep 6 1 b φ), ψ⟫ =
        (0 : ℝ) := by
    have he : ⟪sphereMul 6 a (dirStep 6 1 b φ), ψ⟫ = ⟪dirStep 6 1 b φ, dirStep 6 1 a ψ⟫ :=
      ((sphere_harmonicLadder (d := 6) ha).symm _ _).trans
        (inner_starProjection_of_mem ht (sphereMul 6 a ψ)).symm
    have hzero : ⟪dirStep 6 1 a φ, dirStep 6 1 b ψ⟫ = (0 : ℝ) := by
      rw [hz, inner_zero_left]
    rw [inner_sub_left, inner_dirStep_left _ _ _ hψ, real_inner_smul_left, he]
    linarith only [self_even_strong_pair_common a b hφ hψ, hzero, congrArg (· * ⟪φ, ψ⟫) hab]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (hp _ (Submodule.sub_mem _ (dirStep_mem _ _ _) (Submodule.smul_mem _ _ h₂))))

end HarmonicMap
