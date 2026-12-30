module

public import HarmonicMap.SixSphere.SelfMomentNine
import Mathlib.Tactic.NormNum

/-!
# Pairings of the cubic with degrees two and four

III.3E.5–6, `main.tex` lines 13432–13456. Apply (M.9) on either
side of the cubic with the even field first. This gives the two
mixed coefficients of (M.10).
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The normalized directions give bounds 6.62 and 8.21 on the two adjacent pairings. -/
theorem self_moment_pair_low (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : Fin 6 → ℝ)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    {Q W N : Fin 7 → 𝓛} (hQ : ∀ r, Q r ∈ sphericalHarmonic 6 2)
    (hW : ∀ r, W r ∈ sphericalHarmonic 6 3) (hN : ∀ r, N r ∈ sphericalHarmonic 6 4) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    |selfMomentPair e (-10) 9 t d Q W| ≤
        6.62 * Real.sqrt (selfOddMass Q) * Real.sqrt (selfOddMass W) ∧
      |selfMomentPair e 12 20 t d N W| ≤
        8.21 * Real.sqrt (selfOddMass N) * Real.sqrt (selfOddMass W) := by
  intro t d
  obtain ⟨h₂, h₃, -⟩ := self_moment_nine_directions b v hn
  have hQW := (self_moment_nine e b v (i := 2) (j := 3) (k := 2)
    (.inl ⟨rfl, rfl⟩) le_rfl hQ hW).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hNW := (self_moment_nine e b v (i := 4) (j := 3) (k := 3)
    (.inr ⟨rfl, rfl⟩) (by decide) hN hW).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  norm_num [sphericalEigenvalue, t, d] at hQW hNW ⊢
  exact ⟨hQW, hNW⟩

end HarmonicMap
