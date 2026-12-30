module

public import HarmonicMap.Sphere.DirStep
public import Mathlib.Basic.Real.Basic
import HarmonicMap.SixSphere.SelfMultiplierQuadratic
import HarmonicMap.SixSphere.SelfMultiplierCubic
import HarmonicMap.SixSphere.SelfMultiplierSlices
import HarmonicMap.SixSphere.SelfMultiplierDiagonal
import Mathlib.Tactic.Linarith

/-!
# Second moments of the angular slice fractions

III.2C.2, `main.tex` lines 11309–11334. Centering the fractions gives
the constants under the square roots in the first column of (2C.3).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



/-- A cubic has no slice carrying more than three quarters of its norm squared. -/
theorem self_multiplier_three_quarters (e : OrthonormalBasis (Fin 6) ℝ 𝔽)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 3) (hne : φ ≠ 0) (k : Fin 6) :
    10 * ‖dirStep 5 2 (e k) φ‖ ^ 2 / (3 * ‖φ‖ ^ 2) ≤ 0.75 := by
  have ha := (self_multiplier_cubic hφ _ (e.norm_eq_one k)).1
  have hf := norm_pos_iff.mpr hne
  rw [div_le_iff₀ (by positivity)]
  linarith only [ha]

/-- The general constant 20 improves at degrees two and three. -/
theorem self_multiplier_moment (e : OrthonormalBasis (Fin 6) ℝ 𝔽) (i : ℕ)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) (hne : φ ≠ 0) :
    let n : ℝ := (i : ℝ) + 1
    let ρ := fun k => (2 * n + 4) * ‖dirStep 5 i (e k) φ‖ ^ 2 / (n * ‖φ‖ ^ 2)
    24 * ((∑ k, ρ k ^ 2) - 1 / 6) ≤ if i = 1 then 12.8 else if i = 2 then 11 else 20 := by
  intro n ρ
  obtain ⟨h, hsum, _⟩ := self_multiplier_fractions e i hφ hne
  obtain ⟨ha, hb⟩ := self_multiplier_slices ρ hsum h
  split
  next he =>
    subst i
    have hq : ∑ k, ρ k ^ 2 ≤ 0.7 := by
      unfold ρ n
      have hq := self_multiplier_quadratic e hφ hne
      norm_num at hq ⊢
      exact hq
    linarith only [hq]
  · split
    next he =>
      subst i
      have hc : ∀ k, ρ k ≤ 0.75 := by
        intro k
        unfold ρ n
        have hq := self_multiplier_three_quarters e hφ hne k
        norm_num at hq ⊢
        exact hq
      linarith only [hb hc]
    · linarith only [ha]

end HarmonicMap
