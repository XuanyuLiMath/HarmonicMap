module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.SixSphere.SelfXYTwoSteps
import HarmonicMap.Sphere.DirStep

/-!
# The two neighbors of the angular contraction

III.4C.1, `main.tex` lines 14603–14625. Removing the vector
mean leaves no raising input to scalar degree one.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Project a contraction with the position vector when its vector mean vanishes. -/
theorem self_xy_two_contract (C : Fin 6 → 𝓛)
    (h₀ : ∀ a, (sphericalHarmonic 5 0).starProjection (C a) = 0) (n : ℕ) :
    let F := fun i a => (sphericalHarmonic 5 (i + 1)).starProjection (C a)
    let p := fun i => ∑ a, degreeStep 5 (i + 2) a (F i a)
    let q := fun i => ∑ a, degreeStep 5 i a (F i a)
    (sphericalHarmonic 5 n).starProjection (selfModeContract C) =
      (if 2 ≤ n then p (n - 2) else 0) + q n := by
  intro F p q
  unfold selfModeContract
  rw [map_sum]
  cases n with
  | zero =>
    simp only [self_xy_two_zero, dirStep_single, q, F, ite_eq_right (by decide : ¬2 ≤ 0), zero_add]
  | succ n =>
    simp only [self_xy_two_succ, dirStep_single, sum_add_distrib]
    cases n with
    | zero =>
      simp only [h₀, map_zero, sum_const_zero, q, F, ite_eq_right (by decide : ¬2 ≤ 1), zero_add]
    | succ i =>
      simp only [p, q, F, ite_eq_left (by omega : 2 ≤ i + 2),
        show i + 1 + 1 - 2 = i by omega]

end HarmonicMap
