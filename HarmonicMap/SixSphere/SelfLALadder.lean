module

public import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polarized raising pair on the five-sphere

III.6A.3, (EV8) in `main.tex` lines 18888–18941. Commuting the two
multipliers separates the two orders in the polarized ladder identity.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The upper-step pairing in terms of the two ordered lower-step pairings. -/
theorem self_la_ladder (l : ℕ) (a b : 𝔽) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 (l + 1)) (hψ : ψ ∈ sphericalHarmonic 5 (l + 1)) :
    (2 * (l : ℝ) + 8) * ⟪dirStep 5 (l + 2) a φ, dirStep 5 (l + 2) b ψ⟫ =
      ⟪a, b⟫ * ⟪φ, ψ⟫ - 2 * ⟪dirStep 5 l a φ, dirStep 5 l b ψ⟫ +
        (2 * (l : ℝ) + 6) * ⟪dirStep 5 l b φ, dirStep 5 l a ψ⟫ := by
  have hp : (2 * (l : ℝ) + 5 + 3) *
      (⟪dirStep 5 (l + 2) a φ, dirStep 5 (l + 2) b ψ⟫ +
        ⟪dirStep 5 (l + 2) b φ, dirStep 5 (l + 2) a ψ⟫) =
      2 * (⟪a, b⟫ * ⟪φ, ψ⟫) + (2 * (l : ℝ) + 5 - 1) *
        (⟪dirStep 5 l a φ, dirStep 5 l b ψ⟫ + ⟪dirStep 5 l b φ, dirStep 5 l a ψ⟫) := by
    have h := ladder_split_polar (d := 5) (H := sphericalHarmonic 5) (m := sphereMul 5)
      sphereMul_add sphereMul_smul (fun x hx => sphere_harmonicLadder hx) l a b hφ hψ
    push_cast at h
    exact h
  have h₁ := inner_sphereMul_dirStep (l := l) a b hφ hψ
  have h₂ := inner_sphereMul_dirStep (l := l) b a hφ hψ
  rw [inner_sphereMul_comm] at h₂
  linarith only [hp, congrArg ((2 * (l : ℝ) + 8) * ·) h₁,
    congrArg ((2 * (l : ℝ) + 8) * ·) h₂]

end HarmonicMap
