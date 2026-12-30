module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Analysis.HarmonicLadder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Operator recurrence for a fixed angular direction

III.2C.3, `main.tex` lines 11380–11393. Polarize the ladder identity
on the five-sphere and transfer one step across the pairing. This gives
the recurrence for raising and then lowering along a single unit axis.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Directional steps between two prescribed degrees are adjoints. -/
theorem self_chain_adjoint {m n : ℕ} (a : 𝔽) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 n) (hψ : ψ ∈ sphericalHarmonic 5 m) :
    ⟪dirStep 5 m a φ, ψ⟫ = ⟪φ, dirStep 5 n a ψ⟫ := by
  rw [inner_dirStep_left m a φ hψ, real_inner_comm (dirStep 5 n a ψ) φ,
    inner_dirStep_left n a ψ hφ, ← sphereMul_symm, real_inner_comm]

private theorem chain_ext {i : ℕ} {x y : 𝓛} (hx : x ∈ sphericalHarmonic 5 i)
    (hy : y ∈ sphericalHarmonic 5 i)
    (h : ∀ z ∈ sphericalHarmonic 5 i, ⟪x, z⟫ = ⟪y, z⟫) : x = y := by
  have he := h (x - y) (Submodule.sub_mem _ hx hy)
  have h₀ : ⟪x - y, x - y⟫ = (0 : ℝ) := by rw [inner_sub_left, he, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h₀)

/-- The degree-zero chain starts with squared raising coefficient one sixth. -/
theorem self_chain_operator_zero (a : 𝔽) (ha : ‖a‖ = 1) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 0) :
    (6 : ℝ) • dirStep 5 0 a (dirStep 5 1 a φ) = φ := by
  refine chain_ext (Submodule.smul_mem _ _ (dirStep_mem _ _ _)) hφ fun ψ hψ => ?_
  rw [real_inner_smul_left, self_chain_adjoint a (dirStep_mem 1 a φ) hψ]
  obtain ⟨h₁, h₂⟩ := sphereMul_zero_dirStep a a hφ hψ
  rw [h₁, (sphereMul_zero_dirStep a a hψ hψ).1, real_inner_self_eq_norm_sq, ha] at h₂
  norm_num at h₂
  exact h₂

/-- On every positive degree, the two orders of the directional steps
differ by the identity after multiplication by their ladder coefficients. -/
theorem self_chain_operator (a : 𝔽) (ha : ‖a‖ = 1) (i : ℕ) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) :
    (2 * (i : ℝ) + 8) • dirStep 5 (i + 1) a (dirStep 5 (i + 2) a φ) =
      φ + (2 * (i : ℝ) + 4) • dirStep 5 (i + 1) a (dirStep 5 i a φ) := by
  refine chain_ext (Submodule.smul_mem _ _ (dirStep_mem _ _ _))
    (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (dirStep_mem _ _ _))) fun ψ hψ => ?_
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
    self_chain_adjoint a (dirStep_mem (i + 2) a φ) hψ,
    self_chain_adjoint a (dirStep_mem i a φ) hψ]
  have hnorm {x : 𝓛} (hx : x ∈ sphericalHarmonic 5 (i + 1)) :=
    (sphere_harmonicLadder ha).identity hx (dirStep_mem (i + 2) a x)
      (dirStep_mem i a x) (sphereMul_eq_dirStep_add a hx).1
  have h := hnorm (Submodule.add_mem _ hφ hψ)
  simp only [map_add, norm_add_sq_real] at h
  linear_combination (1 / 2 : ℝ) * (h - hnorm hφ - hnorm hψ)

end HarmonicMap
