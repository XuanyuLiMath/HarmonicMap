module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolating the two endpoint pairings in (WR6)

III.4B.3, `main.tex` lines 14266–14277. The pairing with R times
the linear multiplier is an affine combination of the two endpoint
pairings. Convexity of the square gives the estimate before cancelling R².
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Both endpoint polynomials are continuous functions of the signed height. -/
theorem self_wr_six_b_continuous (b Y C i : ℝ) :
    Continuous (fun t : ℝ => selfWRSixB b Y C i (t ^ 2)) := by
  dsimp only [selfWRSixB, selfWRSixD, selfWRSixW, selfWRSixA, selfWRSixF]
  fun_prop

private theorem wr_six_convex {R x y z P Q : ℝ} (hr : 0 < R) (hr' : R ≤ 1)
    (hx : x ^ 2 ≤ R ^ 2 * P * Q) (hy : y ^ 2 ≤ R ^ 2 * P * Q)
    (he : R * z = (1 - R) * x + R * y) : z ^ 2 ≤ P * Q := by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  rw [← mul_pow, he]
  have hs := sub_nonneg.mpr hr'
  linarith only [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy hr.le,
    mul_nonneg (mul_nonneg hs hr.le) (sq_nonneg (x - y))]

/-- The two endpoint estimates imply the pairing bound for the actual multiplier. -/
theorem self_wr_six_interpolate (a : 𝔼) (ha : ‖a‖ = 1) (b Y C : ℝ) {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let R := selfWRSixR b Y
    let c := C / (25 / 28)
    let P := 0.07 * b ^ 2 + 0.215 * Y ^ 2
    let Q := ∫ t, η t ^ 2 ∂ν
    0 < R → R ≤ 1 →
    (∫ t, selfWRSixB b Y C 0 (t ^ 2) * η t ∂ν) ^ 2 ≤ R ^ 2 * P * Q →
    (∫ t, selfWRSixB b Y C 1 (t ^ 2) * η t ∂ν) ^ 2 ≤ R ^ 2 * P * Q →
      (∫ t, selfWRSixK b Y c (t ^ 2) * η t ∂ν) ^ 2 ≤ P * Q := by
  intro ν R c P Q hr hr' h₀ h₁
  refine wr_six_convex hr hr' h₀ h₁ ?_
  have hi (i : ℝ) : Integrable (fun t => selfWRSixB b Y C i (t ^ 2) * η t) ν :=
    self_pair_integrable a ha ((self_wr_six_b_continuous b Y C i).continuousOn.mul hη)
  have he (x : ℝ) : R * selfWRSixK b Y c x =
      (1 - R) * selfWRSixB b Y C 0 x + R * selfWRSixB b Y C 1 x := by
    have hn : selfWRSixR b Y ≠ 0 := hr.ne'
    unfold R c selfWRSixK selfWRSixL selfWRSixB
    field_simp
    ring
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi 0).const_mul _) ((hi 1).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mul_assoc, he, add_mul, mul_assoc, mul_assoc]

end HarmonicMap
