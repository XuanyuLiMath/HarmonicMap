module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projection of the radius times the rotation coefficient

III.4B.1, `main.tex` lines 14180–14200. As a polynomial in the
radius, rA has only three terms. Integrate its square and the two
low moments before bounding the resulting quadratic in b and Y.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wr_gram_odd (a : 𝔼) (ha : ‖a‖ = 1) (u v w z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, u * r t + v * r t ^ 3 + w * r t ^ 5 + z * r t ^ 7 ∂ν) =
      M * (u + 7 / 8 * v + 63 / 80 * w + 231 / 320 * z) := by
  intro ν r M
  let c : ℕ → ℝ
    | 1 => u
    | 3 => v
    | 5 => w
    | 7 => z
    | _ => 0
  refine Eq.trans ?_ ((self_wr_polynomial_integral a ha 8 c).1.trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    norm_num [sum_range_succ, c, r]
  · norm_num [sum_range_succ, c, selfWRMoment, M]
    ring

private theorem wr_gram_square (a : 𝔼) (ha : ‖a‖ = 1) (x y z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (x * r t + y * r t ^ 3 + z * r t ^ 5) ^ 2 ∂ν) =
      6 / 7 * x ^ 2 + 16 / 21 * (2 * x * y) + 160 / 231 * (y ^ 2 + 2 * x * z) +
      640 / 1001 * (2 * y * z) + 256 / 429 * z ^ 2 := by
  intro ν r
  let c : ℕ → ℝ
    | 2 => x ^ 2
    | 4 => 2 * x * y
    | 6 => y ^ 2 + 2 * x * z
    | 8 => 2 * y * z
    | 10 => z ^ 2
    | _ => 0
  refine Eq.trans ?_ ((self_wr_polynomial_integral a ha 11 c).1.trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    norm_num [sum_range_succ, c, r]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem wr_gram_bound (b Y M : ℝ) (hM : 0.920388 ≤ M) :
    let x := 212703 / 5600 * b - 40749 / 5600 * Y
    let y := -7269 / 560 * b - 88 / 35 * Y
    let z := 9 / 160 * b + 3 / 160 * Y
    let p := x + 7 / 8 * y + 63 / 80 * z + 231 / 320 * 0
    let q := 6 / 7 * x + 7 / 8 * (6 / 7 * y - x) + 63 / 80 * (6 / 7 * z - y) +
      231 / 320 * (-z)
    6 / 7 * x ^ 2 + 16 / 21 * (2 * x * y) + 160 / 231 * (y ^ 2 + 2 * x * z) +
        640 / 1001 * (2 * y * z) + 256 / 429 * z ^ 2 - (M * p) ^ 2 - 147 / 4 * (M * q) ^ 2 ≤
      0.38 * b ^ 2 + 0.04 * Y ^ 2 := by
  intro x y z p q
  have hs (t : ℝ) : (0.920388 * t) ^ 2 ≤ (M * t) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hM 2) (sq_nonneg t)
  refine (sub_le_sub (sub_le_sub_left (hs p) _)
    (mul_le_mul_of_nonneg_left (hs q) (by norm_num : (0 : ℝ) ≤ 147 / 4))).trans ?_
  dsimp only [p, q, x, y, z]
  linarith only [sq_nonneg b, sq_nonneg Y, sq_nonneg (b + Y)]

/-- The squared norm of the projection of rA off the constant and the quadratic. -/
theorem self_wr_five_gram (a : 𝔼) (ha : ‖a‖ = 1) (b Y : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let f := fun t => r t * selfWRSixA b Y (t ^ 2)
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    (∫ t, f t ^ 2 ∂ν) - (∫ t, f t ∂ν) ^ 2 - 147 / 4 * (∫ t, q t * f t ∂ν) ^ 2 ≤
      0.38 * b ^ 2 + 0.04 * Y ^ 2 := by
  intro ν r f q
  let x := 212703 / 5600 * b - 40749 / 5600 * Y
  let y := -7269 / 560 * b - 88 / 35 * Y
  let z := 9 / 160 * b + 3 / 160 * Y
  have hr : ∀ᵐ t ∂ν, t ^ 2 = 1 - r t ^ 2 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le, sub_sub_cancel]
  have hf : f =ᵐ[ν] fun t => x * r t + y * r t ^ 3 + z * r t ^ 5 := by
    filter_upwards [hr] with t ht
    unfold f
    rw [ht]
    dsimp only [selfWRSixA, x, y, z]
    ring
  have hsq : (∫ t, f t ^ 2 ∂ν) = ∫ t, (x * r t + y * r t ^ 3 + z * r t ^ 5) ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hf] with t ht
    rw [ht]
  have hp : (∫ t, f t ∂ν) = ∫ t, x * r t + y * r t ^ 3 + z * r t ^ 5 + 0 * r t ^ 7 ∂ν := by
    simpa only [zero_mul, add_zero] using integral_congr_ae hf
  have hq : (∫ t, q t * f t ∂ν) = ∫ t, 6 / 7 * x * r t + (6 / 7 * y - x) * r t ^ 3 +
      (6 / 7 * z - y) * r t ^ 5 + (-z) * r t ^ 7 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hf, hr] with t ht ht'
    unfold q
    rw [ht, ht']
    ring
  rw [hsq, hp, hq, wr_gram_square a ha x y z, wr_gram_odd a ha x y z 0,
    wr_gram_odd a ha (6 / 7 * x) (6 / 7 * y - x) (6 / 7 * z - y) (-z)]
  exact wr_gram_bound b Y _ (by linarith only [Real.pi_gt_d6])

end HarmonicMap
