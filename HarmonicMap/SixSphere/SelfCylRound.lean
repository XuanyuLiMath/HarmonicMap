module

public import HarmonicMap.Defs.SelfCyl

/-!
# The finite filtration by round degree

III.2A.1 and III.4E.3 of `main.tex`. Coordinate multiplication raises
the degree bound by one. Orthogonality to all lower degrees isolates
the top degree inside the finite span.
-/

open MeasureTheory Submodule
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- A round harmonic belongs to every filtration space at or above its degree. -/
theorem self_cyl_round_mem {j k : ℕ} (h : k ≤ j) {φ : 𝓛} (hp : φ ∈ sphericalHarmonic 6 k) :
    φ ∈ selfCylRound j := by
  unfold selfCylRound
  exact Submodule.subset_span ⟨k, h, hp⟩

/-- The round degree filtration is increasing. -/
theorem self_cyl_round_mono {i j : ℕ} (h : i ≤ j) : selfCylRound i ≤ selfCylRound j := by
  unfold selfCylRound
  apply Submodule.span_mono
  rintro φ ⟨k, hk, hp⟩
  exact ⟨k, hk.trans h, hp⟩

/-- Multiplication by a linear form increases the round degree by at most one. -/
theorem self_cyl_round_mul {j : ℕ} {φ : 𝓛} (hp : φ ∈ selfCylRound j) (a : 𝔼) :
    sphereMul 6 a φ ∈ selfCylRound (j + 1) := by
  suffices h : selfCylRound j ≤ (selfCylRound (j + 1)).comap (sphereMul 6 a).toLinearMap from
    h hp
  apply Submodule.span_le.mpr
  rintro ψ ⟨k, hk, hψ⟩
  change sphereMul 6 a ψ ∈ selfCylRound (j + 1)
  cases k with
  | zero =>
    rw [(sphereMul_zero_dirStep a a hψ hψ).1]
    exact self_cyl_round_mem (by omega) (dirStep_mem 1 a ψ)
  | succ l =>
    rw [(sphereMul_eq_dirStep_add a hψ).1]
    exact Submodule.add_mem _
      (self_cyl_round_mem (by omega) (dirStep_mem (l + 2) a ψ))
      (self_cyl_round_mem (by omega) (dirStep_mem l a ψ))

/-- Orthogonality to every lower round harmonic forces the top degree. -/
theorem self_cyl_round_exact {j : ℕ} {φ : 𝓛} (hp : φ ∈ selfCylRound j)
    (ho : ∀ k < j, ∀ ψ ∈ sphericalHarmonic 6 k, ⟪φ, ψ⟫ = 0) :
    φ ∈ sphericalHarmonic 6 j := by
  let P := (sphericalHarmonic 6 j).starProjection φ
  have hP : P ∈ sphericalHarmonic 6 j := Submodule.starProjection_apply_mem _ _
  have hsub : selfCylRound j ≤ (ℝ ∙ (φ - P))ᗮ := by
    apply Submodule.span_le.mpr
    rintro ψ ⟨k, hk, hψ⟩
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    rcases hk.eq_or_lt with rfl | h
    · exact Submodule.starProjection_inner_eq_zero φ ψ hψ
    · have hzero : ⟪P, ψ⟫ = 0 :=
        sphericalHarmonic_orthogonalFamily 6 h.ne' ⟨P, hP⟩ ⟨ψ, hψ⟩
      rw [inner_sub_left, ho k h ψ hψ, hzero, sub_zero]
  have hd := hsub (Submodule.sub_mem _ hp (self_cyl_round_mem le_rfl hP))
  have he : φ = P := sub_eq_zero.mp
    (inner_self_eq_zero.mp (mem_orthogonal_singleton_iff_inner_right.mp hd))
  exact he.symm ▸ hP

end HarmonicMap
