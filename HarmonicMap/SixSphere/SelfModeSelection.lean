module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.Sphere.DirStep

/-!
# Which components can enter the adjacent contractions

III.2C.3, `main.tex` lines 11339–11362. A contraction from the
lowering space at the earlier degree cannot meet the next degree.
A contraction from the raising space at the later degree cannot
meet the previous one. Tangential contractions vanish identically.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



/-- The fixed-direction component stays in the same degree. -/
theorem self_mode_axis_mem (a : 𝔽) {i : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 i) :
    selfModeAxis a b ∈ sphericalHarmonic 5 i :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hb k)

/-- A contraction of any different degree is orthogonal to the fixed-direction component. -/
theorem self_mode_selection (a : 𝔽) {i j : ℕ} (hne : i ≠ j) {b c : Fin 6 → 𝓛}
    (hb : selfModeContract b ∈ sphericalHarmonic 5 i)
    (hc : ∀ k, c k ∈ sphericalHarmonic 5 j) :
    ⟪selfModeContract b, selfModeAxis a c⟫ = 0 := by
  have ho := (sphere_harmonicLadder (d := 5)
    (e := EuclideanSpace.single (0 : Fin 6) 1) (by simp)).orthogonal
  exact ho i j hne _ hb _ (self_mode_axis_mem a hc)

/-- In degree j only the j-th projection of the other contraction contributes.
At adjacent degrees this selects Aᵢ for I₁ and Lᵢ₊₁ for I₂. -/
theorem self_mode_project_pair (a : 𝔽) (j : ℕ) {b c : Fin 6 → 𝓛}
    (hc : ∀ k, c k ∈ sphericalHarmonic 5 j) :
    ⟪selfModeContract b, selfModeAxis a c⟫ =
      ⟪∑ k, degreeStep 5 j k (b k), selfModeAxis a c⟫ := by
  have h := Submodule.inner_starProjection_left_eq_right (sphericalHarmonic 5 j)
    (selfModeContract b) (selfModeAxis a c)
  rw [Submodule.starProjection_eq_self_iff.mpr (self_mode_axis_mem a hc), selfModeContract,
    map_sum] at h
  exact h.symm

end HarmonicMap
