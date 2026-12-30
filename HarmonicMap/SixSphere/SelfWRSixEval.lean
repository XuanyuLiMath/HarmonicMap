module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.NormNum

/-!
# Ordinary moments for the polynomial checks in (WR6)

III.4B.2–3 of `main.tex`. The squared height has known moments.
The three cutoffs suffice for the weighted mean, low cost and
the two endpoint projections.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Moment evaluation through degree 4 in the squared height. -/
theorem self_wr_six_eval_4 (a : 𝔼) (ha : ‖a‖ = 1)
    (c0 c1 c2 c3 c4 : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 ∂ν) =
      c0 * (15 / 15) + c1 * (15 / 105) + c2 * (15 / 315) + c3 * (15 / 693) +
      c4 * (15 / 1287) := by
  intro ν
  have hi (c : ℝ) (j : ℕ) : Integrable (fun t : ℝ => c * (t ^ 2) ^ j) ν :=
    self_pair_integrable a ha
      (continuous_const.mul ((continuous_id.pow 2).pow j)).continuousOn
  have hm (j : ℕ) : (∫ t, (t ^ 2) ^ j ∂ν) =
      15 / ((2 * (j : ℝ) + 1) * (2 * j + 3) * (2 * j + 5)) :=
    (self_even_moments a ha j).2.1
  have h0 : Integrable (fun t => c0 * (t ^ 2) ^ 0) ν :=
    hi c0 0
  have h1 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1) ν :=
    h0.add (hi c1 1)
  have h2 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2) ν :=
    h1.add (hi c2 2)
  have h3 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3) ν :=
    h2.add (hi c3 3)
  rw [integral_add h3 (hi c4 4)]
  rw [integral_add h2 (hi c3 3)]
  rw [integral_add h1 (hi c2 2)]
  rw [integral_add h0 (hi c1 1)]
  simp only [integral_const_mul, hm]
  norm_num

/-- Moment evaluation through degree 7 in the squared height. -/
theorem self_wr_six_eval_7 (a : 𝔼) (ha : ‖a‖ = 1)
    (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7 ∂ν) =
      c0 * (15 / 15) + c1 * (15 / 105) + c2 * (15 / 315) + c3 * (15 / 693) +
      c4 * (15 / 1287) + c5 * (15 / 2145) + c6 * (15 / 3315) + c7 * (15 / 4845) := by
  intro ν
  have hi (c : ℝ) (j : ℕ) : Integrable (fun t : ℝ => c * (t ^ 2) ^ j) ν :=
    self_pair_integrable a ha
      (continuous_const.mul ((continuous_id.pow 2).pow j)).continuousOn
  have hm (j : ℕ) : (∫ t, (t ^ 2) ^ j ∂ν) =
      15 / ((2 * (j : ℝ) + 1) * (2 * j + 3) * (2 * j + 5)) :=
    (self_even_moments a ha j).2.1
  have h0 : Integrable (fun t => c0 * (t ^ 2) ^ 0) ν :=
    hi c0 0
  have h1 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1) ν :=
    h0.add (hi c1 1)
  have h2 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2) ν :=
    h1.add (hi c2 2)
  have h3 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3) ν :=
    h2.add (hi c3 3)
  have h4 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4) ν :=
    h3.add (hi c4 4)
  have h5 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5) ν :=
    h4.add (hi c5 5)
  have h6 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6) ν :=
    h5.add (hi c6 6)
  rw [integral_add h6 (hi c7 7)]
  rw [integral_add h5 (hi c6 6)]
  rw [integral_add h4 (hi c5 5)]
  rw [integral_add h3 (hi c4 4)]
  rw [integral_add h2 (hi c3 3)]
  rw [integral_add h1 (hi c2 2)]
  rw [integral_add h0 (hi c1 1)]
  simp only [integral_const_mul, hm]
  norm_num

/-- Moment evaluation through degree 12 in the squared height. -/
theorem self_wr_six_eval_12 (a : 𝔼) (ha : ‖a‖ = 1)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7 + c8 * (t ^ 2) ^ 8 +
        c9 * (t ^ 2) ^ 9 + c10 * (t ^ 2) ^ 10 + c11 * (t ^ 2) ^ 11 +
        c12 * (t ^ 2) ^ 12 ∂ν) =
      c0 * (15 / 15) + c1 * (15 / 105) + c2 * (15 / 315) + c3 * (15 / 693) +
      c4 * (15 / 1287) + c5 * (15 / 2145) + c6 * (15 / 3315) + c7 * (15 / 4845) +
      c8 * (15 / 6783) + c9 * (15 / 9177) + c10 * (15 / 12075) + c11 * (15 / 15525) +
      c12 * (15 / 19575) := by
  intro ν
  have hi (c : ℝ) (j : ℕ) : Integrable (fun t : ℝ => c * (t ^ 2) ^ j) ν :=
    self_pair_integrable a ha
      (continuous_const.mul ((continuous_id.pow 2).pow j)).continuousOn
  have hm (j : ℕ) : (∫ t, (t ^ 2) ^ j ∂ν) =
      15 / ((2 * (j : ℝ) + 1) * (2 * j + 3) * (2 * j + 5)) :=
    (self_even_moments a ha j).2.1
  have h0 : Integrable (fun t => c0 * (t ^ 2) ^ 0) ν :=
    hi c0 0
  have h1 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1) ν :=
    h0.add (hi c1 1)
  have h2 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2) ν :=
    h1.add (hi c2 2)
  have h3 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3) ν :=
    h2.add (hi c3 3)
  have h4 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4) ν :=
    h3.add (hi c4 4)
  have h5 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5) ν :=
    h4.add (hi c5 5)
  have h6 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6) ν :=
    h5.add (hi c6 6)
  have h7 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7) ν :=
    h6.add (hi c7 7)
  have h8 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7 + c8 * (t ^ 2) ^ 8) ν :=
    h7.add (hi c8 8)
  have h9 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7 + c8 * (t ^ 2) ^ 8 +
        c9 * (t ^ 2) ^ 9) ν :=
    h8.add (hi c9 9)
  have h10 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7 + c8 * (t ^ 2) ^ 8 +
        c9 * (t ^ 2) ^ 9 + c10 * (t ^ 2) ^ 10) ν :=
    h9.add (hi c10 10)
  have h11 : Integrable (fun t => c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7 + c8 * (t ^ 2) ^ 8 +
        c9 * (t ^ 2) ^ 9 + c10 * (t ^ 2) ^ 10 + c11 * (t ^ 2) ^ 11) ν :=
    h10.add (hi c11 11)
  rw [integral_add h11 (hi c12 12)]
  rw [integral_add h10 (hi c11 11)]
  rw [integral_add h9 (hi c10 10)]
  rw [integral_add h8 (hi c9 9)]
  rw [integral_add h7 (hi c8 8)]
  rw [integral_add h6 (hi c7 7)]
  rw [integral_add h5 (hi c6 6)]
  rw [integral_add h4 (hi c5 5)]
  rw [integral_add h3 (hi c4 4)]
  rw [integral_add h2 (hi c3 3)]
  rw [integral_add h1 (hi c2 2)]
  rw [integral_add h0 (hi c1 1)]
  simp only [integral_const_mul, hm]
  norm_num

end HarmonicMap
