module

public import HarmonicMap.SixSphere.SelfMomentNineAction
public import HarmonicMap.SixSphere.SelfMomentNineMul

/-!
# The weak component of the adjacent-degree pairing

III.3E.5, `main.tex` lines 13411–13416. When the even input has
only its last row, the skew terms vanish. Apply (M.9) to the single
coordinate multiplier in direction 8t + ad.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The weak pairing uses the norm of the combined scalar direction. -/
theorem self_moment_nine_scalar (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (g a : ℝ)
    (t d : Fin 6 → ℝ) {i j : ℕ} (hij : i + 1 = j ∨ j + 1 = i)
    {U V : Fin 7 → 𝓛} (hu : ∀ r : Fin 6, U r.castSucc = 0)
    (hU : U (Fin.last 6) ∈ sphericalHarmonic 6 i)
    (hV : V (Fin.last 6) ∈ sphericalHarmonic 6 j) :
    |selfMomentPair e g a t d U V| ≤
      Real.sqrt (∑ i, (8 * t i + a * d i) ^ 2) / 2 * ‖U (Fin.last 6)‖ * ‖V (Fin.last 6)‖ := by
  let w := fun i => 8 * t i + a * d i
  have hp : selfMomentPair e g a t d U V =
      ⟪sphereMul 6 (selfMomentLift e w) (U (Fin.last 6)), V (Fin.last 6)⟫ := by
    simp only [selfMomentPair, Fin.sum_univ_castSucc (n := 6), hu, map_zero, inner_zero_left,
      sub_self, mul_zero, sum_const_zero, zero_add, self_moment_lift_mul, sum_inner,
      real_inner_smul_left, w]
  have h := self_moment_nine_mul (selfMomentLift e w) hij hU hV
  rw [← Real.sqrt_sq (norm_nonneg (selfMomentLift e w)), self_moment_lift_norm] at h
  rw [hp]
  exact h

end HarmonicMap
