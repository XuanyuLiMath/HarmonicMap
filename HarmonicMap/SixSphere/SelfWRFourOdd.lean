module

public import HarmonicMap.Defs.SelfWRFour
public import HarmonicMap.SixSphere.SelfWRFiveIntegral
import HarmonicMap.SixSphere.SelfG16Moment
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two odd radius projections in (4B.3)

III.4B.6, `main.tex` lines 14445–14490. The degree-one projection
uses three radius moments and the unprojected square uses ordinary
height moments. Keep the first moment of M for the signed linear term.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wr_four_odd_eval (a : 𝔼) (ha : ‖a‖ = 1) (f : ℝ → ℝ) (p q s : ℝ)
    (hf : ∀ t, f t = p + q * t ^ 2 + s * (t ^ 2) ^ 2) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let r := fun t => Real.sqrt (1 - x t)
    let J := p / 8 + 3 / 80 * q + s / 64
    let I := ∫ t, x t * r t * f t ∂ν
    I = 75 * Real.pi / 256 * J ∧
      (∫ t, x t * (1 - x t) * f t ^ 2 ∂ν) - 7 * I ^ 2 ≤
        2 / 21 * p ^ 2 + 4 / 77 * p * q + 10 / 1001 * (q ^ 2 + 2 * p * s) +
          4 / 429 * q * s + 6 / 2431 * s ^ 2 - 7 * (0.92038 * J) ^ 2 := by
  intro ν x r J I
  have hi : I = 75 * Real.pi / 256 * J := by
    refine Eq.trans ?_ ((self_wr_five_integral a ha p q s 0 1).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [x, r]
      rw [hf]
      ring
    · unfold J
      ring
  have hj : (0.92038 * J) ^ 2 ≤ I ^ 2 := by
    rw [hi, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) self_radial_reference_bounds.1.le 2) (sq_nonneg _)
  refine ⟨hi, sub_le_sub (le_of_eq ?_) (mul_le_mul_of_nonneg_left hj (by norm_num))⟩
  let d := q ^ 2 + 2 * p * s
  refine Eq.trans ?_ ((self_wr_six_eval_7 a ha 0 (p ^ 2) (2 * p * q - p ^ 2)
    (d - 2 * p * q) (2 * q * s - d) (s ^ 2 - 2 * q * s) (-(s ^ 2)) 0).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [x, d]
    rw [hf]
    ring
  · unfold d
    ring

private theorem wr_four_odd_a (b v : ℝ) :
    let p := 17541 / 700 * b - 13681 / 140 * v
    let q := 3603 / 280 * b + 1387 / 56 * v
    let s := 9 / 160 * b + 3 / 16 * v
    let J := p / 8 + 3 / 80 * q + s / 64
    2 / 21 * p ^ 2 + 4 / 77 * p * q + 10 / 1001 * (q ^ 2 + 2 * p * s) +
      4 / 429 * q * s + 6 / 2431 * s ^ 2 - 7 * (0.92038 * J) ^ 2 ≤
        0.26 * selfWRSixR b (10 * v) := by
  dsimp only [selfWRSixR]
  rw [show (0.03857 : ℝ) = 3857 / 100000 by norm_num, div_div_eq_mul_div]
  linarith only [sq_nonneg b, sq_nonneg v, sq_nonneg (7 * b - 15 * v)]

private theorem wr_four_odd_m (b v : ℝ) :
    let p := -4687813 / 114800 * b + 718407 / 5740 * v
    let q := 1069363 / 18368 * b - 162 / 7 * v
    let s := 1347 / 320 * b - 3 / 16 * v
    let J := p / 8 + 3 / 80 * q + s / 64
    2 / 21 * p ^ 2 + 4 / 77 * p * q + 10 / 1001 * (q ^ 2 + 2 * p * s) +
      4 / 429 * q * s + 6 / 2431 * s ^ 2 - 7 * (0.92038 * J) ^ 2 ≤
        21 * b ^ 2 - 62 * b * v + 57 * v ^ 2 := by
  dsimp only
  linarith only [sq_nonneg b, sq_nonneg v, sq_nonneg (b + v)]

private theorem wr_four_odd_linear (b v : ℝ) :
    let p := -4687813 / 114800 * b + 718407 / 5740 * v
    let q := 1069363 / 18368 * b - 162 / 7 * v
    let s := 1347 / 320 * b - 3 / 16 * v
    let J := p / 8 + 3 / 80 * q + s / 64
    |75 * Real.pi / 256 * J - 1 / 7 * selfWRFourMoment b (10 * v)| ≤
      0.06 * (|b| + |v|) := by
  intro p q s J
  let L := 75 * Real.pi / 256
  let B := -83915291 / 29388800 * L + 18 / 7
  let D := 4341891 / 293888 * L - 95 / 7
  have hl : 0.92038 < L ∧ L < 0.9204 := self_radial_reference_bounds
  have hb : |B| ≤ 0.06 := by
    unfold B
    rw [abs_le]
    constructor <;> linarith only [hl.1, hl.2]
  have hd : |D| ≤ 0.06 := by
    unfold D
    rw [abs_le]
    constructor <;> linarith only [hl.1, hl.2]
  have he : 75 * Real.pi / 256 * J - 1 / 7 * selfWRFourMoment b (10 * v) = B * b + D * v := by
    unfold J p q s selfWRFourMoment B D L
    ring
  rw [he, mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

/-- The odd projections of zrA and zrM and the linear residual of M. -/
theorem self_wr_four_odd (a : 𝔼) (ha : ‖a‖ = 1) (b v : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 10 * v
    let x := fun t : ℝ => t ^ 2
    let r := fun t => Real.sqrt (1 - x t)
    let A := fun t => selfWRSixA b Y (x t)
    let M := fun t => selfWRFourM b Y (x t)
    let R := selfWRSixR b Y
    let m := selfWRFourMoment b Y
    let V := fun f : ℝ → ℝ => (∫ t, x t * (1 - x t) * f t ^ 2 ∂ν) -
      7 * (∫ t, x t * r t * f t ∂ν) ^ 2
    V A ≤ 0.26 * R ∧ V M ≤ 21 * b ^ 2 - 62 * b * v + 57 * v ^ 2 ∧
      |∫ t, x t * (r t * M t - m) ∂ν| ≤ 0.06 * (|b| + |v|) := by
  intro ν Y x r A M R m V
  have hA := wr_four_odd_eval a ha A (17541 / 700 * b - 13681 / 140 * v)
    (3603 / 280 * b + 1387 / 56 * v) (9 / 160 * b + 3 / 16 * v) (by
      intro t
      dsimp only [A, Y, x, selfWRSixA]
      ring)
  have hM := wr_four_odd_eval a ha M (-4687813 / 114800 * b + 718407 / 5740 * v)
    (1069363 / 18368 * b - 162 / 7 * v) (1347 / 320 * b - 3 / 16 * v) (by
      intro t
      dsimp only [M, Y, x, selfWRFourM, selfWRU, selfWRSixF, selfWRSixA]
      ring)
  refine ⟨hA.2.trans (wr_four_odd_a b v), hM.2.trans (wr_four_odd_m b v), ?_⟩
  have ix : Integrable x ν := self_pair_integrable a ha (continuousOn_id.pow 2)
  have im : Integrable (fun t => x t * r t * M t) ν := self_pair_integrable a ha (by
    unfold r M x selfWRFourM selfWRU selfWRSixF selfWRSixA
    fun_prop)
  have hx : (∫ t, x t ∂ν) = 1 / 7 := by
    have h := (self_even_moments a ha 1).2.1
    norm_num at h
    exact h
  simp_rw [mul_sub, ← mul_assoc]
  rw [integral_sub im (ix.mul_const m), integral_mul_const, hx, hM.1]
  exact wr_four_odd_linear b v

end HarmonicMap
