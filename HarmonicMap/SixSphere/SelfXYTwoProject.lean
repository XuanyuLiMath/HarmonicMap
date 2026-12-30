module

public import HarmonicMap.SixSphere.SelfXYTwoContract
public import HarmonicMap.SixSphere.SelfXYTwoRotation
import Mathlib.Tactic.Ring

/-!
# Projection of the scalar error before multiplication

III.4C.1, (XY2) of `main.tex`. Apply the rotation formula to
the mean-free vector harmonics. The first two scalar degrees
receive only the lowering contribution.
-/

open MeasureTheory Finset
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The two contractions of the rotation error in a given degree. -/
theorem self_xy_two_project {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (u : ℝ) (C : Fin 6 → 𝓛)
    (h₀ : ∀ a, (sphericalHarmonic 5 0).starProjection (C a) = 0)
    (hc : ∀ i a, (sphericalHarmonic 5 (i + 1)).starProjection (C a) =
      u • harmonicProj 5 (i + 1) (fun η => B η a) -
        harmonicProj 5 (i + 1) (fun η => currentOperator B η a)) (n : ℕ) :
    let b := fun i a => harmonicProj 5 (i + 1) fun η => B η a
    let p := fun i => ∑ a, degreeStep 5 (i + 2) a (b i a)
    let q := fun i => ∑ a, degreeStep 5 i a (b i a)
    (sphericalHarmonic 5 n).starProjection (selfModeContract C) =
      (if 2 ≤ n then ((n : ℝ) - 1 + u) • p (n - 2) else 0) +
        (u - ((n : ℝ) + 5)) • q n := by
  intro b p q
  have h := self_xy_two_contract C h₀ n
  dsimp only at h
  rw [h]
  congr 1
  · split
    · rename_i hn
      have hr := (self_xy_two_rotation (n - 2) hB).1
      simp only [hc, map_sub, map_smul, sum_sub_distrib, ← smul_sum]
      dsimp only at hr
      rw [hr, ← sub_smul, Nat.cast_sub hn, Nat.cast_ofNat]
      unfold p b
      congr 1
      ring
    · rfl
  · have hl := (self_xy_two_rotation n hB).2
    simp only [hc, map_sub, map_smul, sum_sub_distrib, ← smul_sum]
    dsimp only at hl
    rw [hl, ← sub_smul]

end HarmonicMap
