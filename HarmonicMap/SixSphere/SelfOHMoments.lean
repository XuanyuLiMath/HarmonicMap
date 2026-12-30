module

public import HarmonicMap.SixSphere.SelfWRIntegral
public import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfOH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The four height moments for (OH1)

III.5E.3 of `main.tex`. Evaluate the centered variance directly
with the polynomial recurrence from (WR6).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The centered and uncentered price bounds in (OH1). -/
theorem self_oh_moments (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    9.30 < 7 * (∫ t, t ^ 2 * selfOHW (r t) ∂ν) ∧
      7 * (∫ t, t ^ 2 *
        ((selfOHB (r t) - 487) ^ 2 / 720 + (selfOHV (r t) + 1155) ^ 2 / 10080) ∂ν) < 77 ∧
      7 * (∫ t, t ^ 2 * selfOHZero (r t) ∂ν) < 4.58 ∧
      7 * (∫ t, t ^ 2 * selfOHThree (r t) ∂ν) < 9.59 := by
  intro ν r
  let M := 75 * Real.pi / 256
  have eval (f : ℝ → ℝ) (n : ℕ) (c : ℕ → ℝ)
      (hf : ∀ x, f x = ∑ j ∈ range n, c j * x ^ j) :
      (∫ t, t ^ 2 * f (r t) ∂ν) = ∑ j ∈ range n, c j * (selfWRMoment M j / (7 + (j : ℝ))) := by
    simp_rw [hf]
    exact (self_wr_polynomial_integral a ha n c).2
  have hm : M < 0.9204 := self_radial_reference_bounds.2
  have hl : 0.92038 < M := self_radial_reference_bounds.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · let c : ℕ → ℝ
      | 0 => -8 / 5
      | 1 => -297947 / 10000
      | 2 => 2621 / 50
      | 3 => -19773 / 2000
      | 4 => 57 / 5
      | _ => 0
    have h := eval selfOHW 5 c (by
      intro x
      norm_num [sum_range_succ, c, selfOHW]
      ring)
    rw [h]
    norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [hm, hl]
  · let c : ℕ → ℝ
      | 0 => 717344414767 / 806400000
      | 1 => -3575427097 / 22400000
      | 2 => -42604234800049 / 20160000000
      | 3 => -3772835496039 / 4480000000
      | 4 => 20473315035321737 / 8064000000000
      | 5 => 11455168157 / 64000000
      | 6 => -288712822000207 / 1008000000000
      | 7 => -39157044027 / 4480000000
      | 8 => 5852189024489 / 672000000000
      | 9 => -22974633 / 560000000
      | 10 => 21937617581 / 224000000000
      | 12 => 212856303 / 896000000000
      | _ => 0
    have h := eval (fun r =>
      ((selfOHB r - 487) ^ 2 / 720 + (selfOHV r + 1155) ^ 2 / 10080)) 13 c (by
      intro x
      norm_num [sum_range_succ, c, selfOHB, selfOHV]
      ring)
    rw [h]
    norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [hm, hl]
  · let c : ℕ → ℝ
      | 0 => 681 / 10
      | 2 => -1001 / 4
      | 4 => 290
      | 6 => -100
      | _ => 0
    have h := eval selfOHZero 7 c (by
      intro x
      norm_num [sum_range_succ, c, selfOHZero]
      ring)
    rw [h]
    norm_num [sum_range_succ, c, selfWRMoment]
  · let c : ℕ → ℝ
      | 0 => 28469 / 250
      | 2 => -48892 / 125
      | 4 => 2152 / 5
      | 6 => -140
      | _ => 0
    have h := eval selfOHThree 7 c (by
      intro x
      norm_num [sum_range_succ, c, selfOHThree]
      ring)
    rw [h]
    norm_num [sum_range_succ, c, selfWRMoment]

end HarmonicMap
