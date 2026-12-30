module

public import HarmonicMap.SixSphere.SelfModeRotation
import HarmonicMap.SixSphere.SelfModeProjection
import HarmonicMap.Analysis.HarmonicLadder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Contractions of the angular rotation

III.2C.1 and III.4C.1, `main.tex` lines 11214–11248 and 14603–14625.
Contract the rotation identity with the coordinate vector. Uniqueness
of the two neighboring degrees gives the two coefficients of (XY2).
-/

open MeasureTheory Finset
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem xy_rotation_factors (i : ℕ) (p q : 𝓛) :
    p + q + (2 * (i : ℝ) + 4) • (((i : ℝ) + 4) / (2 * i + 4)) • q -
        (2 * (i : ℝ) + 8) • ((((i + 1 : ℕ) : ℝ) + 1) / (2 * ((i + 1 : ℕ) : ℝ) + 6)) • p =
      (-((i : ℝ) + 1)) • p + ((i : ℝ) + 5) • q := by
  have hu : (2 * (i : ℝ) + 8) * ((((i + 1 : ℕ) : ℝ) + 1) /
      (2 * ((i + 1 : ℕ) : ℝ) + 6)) = i + 2 := by
    push_cast
    field_simp
    ring
  have hv : (2 * (i : ℝ) + 4) * (((i : ℝ) + 4) / (2 * i + 4)) = i + 4 := by
    field_simp
  rw [smul_smul, smul_smul, hu, hv]
  module

/-- Rotation acts on the upper and lower contractions by −(i+1) and i+5. -/
theorem self_xy_two_rotation (i : ℕ) {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) :
    let b := fun a => harmonicProj 5 (i + 1) fun η => B η a
    let c := fun a => harmonicProj 5 (i + 1) fun η => currentOperator B η a
    (∑ a, degreeStep 5 (i + 2) a (c a)) =
        (-((i : ℝ) + 1)) • (∑ a, degreeStep 5 (i + 2) a (b a)) ∧
      (∑ a, degreeStep 5 i a (c a)) = ((i : ℝ) + 5) • (∑ a, degreeStep 5 i a (b a)) := by
  intro b c
  let p := ∑ a, degreeStep 5 (i + 2) a (b a)
  let q := ∑ a, degreeStep 5 i a (b a)
  have hp : p ∈ sphericalHarmonic 5 (i + 2) :=
    Submodule.sum_mem _ fun a _ => degreeStep_mem _ a (b a)
  have hq : q ∈ sphericalHarmonic 5 i :=
    Submodule.sum_mem _ fun a _ => degreeStep_mem _ a (b a)
  have hb (a) : b a ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem 5 _ _
  have hc (a) : c a ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem 5 _ _
  have he : (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (b a)) = p + q :=
    self_mode_neighbours i hb
  have hr (a) : c a = b a + (2 * (i : ℝ) + 4) • degreeStep 5 (i + 1) a q -
      (2 * (i : ℝ) + 8) • degreeStep 5 (i + 1) a p := self_mode_rotation i hB a
  have hs : (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (c a)) =
      (-((i : ℝ) + 1)) • p + ((i : ℝ) + 5) • q := by
    simp only [hr, map_sub, map_add, map_smul, sum_sub_distrib, sum_add_distrib, ← smul_sum,
      he, self_mode_lowering i hq, self_mode_raising (i + 1) hp]
    exact xy_rotation_factors i p q
  have hc' (j : ℕ) : (∑ a, degreeStep 5 j a (c a)) ∈ sphericalHarmonic 5 j :=
    Submodule.sum_mem _ fun a _ => degreeStep_mem j a (c a)
  have hm := sphere_harmonicLadder (d := 5) (e := EuclideanSpace.single (0 : Fin 6) 1)
    (by simp)
  exact hm.parts_unique (by omega : i + 2 ≠ i) (hc' (i + 2)) (hc' i)
    (Submodule.smul_mem _ _ hp) (Submodule.smul_mem _ _ hq)
    ((self_mode_neighbours i hc).symm.trans hs)

end HarmonicMap
