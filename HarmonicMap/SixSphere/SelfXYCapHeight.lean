module

public import HarmonicMap.SixSphere.SelfSignedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Restriction of the displacement error to a height cap

III.4C.1, `main.tex` lines 14583–14591. The signed height density
is even. The positive part vanishes between the two caps. On the
positive cap the height is at least 0.8, which supplies the factor
of z needed for integration in the radius.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem xy_cap_even {g : ℝ → ℝ} (hg : Continuous g)
    (he : ∀ t, g (-t) = g t) (hz : ∀ t ∈ Icc (0 : ℝ) 0.8, g t = 0) :
    (∫ t in (-1 : ℝ)..1, g t) = 2 * ∫ t in (0.8 : ℝ)..1, g t := by
  have hr : (∫ t in (0 : ℝ)..1, g t) = ∫ t in (-1 : ℝ)..0, g t := by
    calc
      _ = ∫ t in (0 : ℝ)..1, g (-t) :=
        intervalIntegral.integral_congr fun t _ => (he t).symm
      _ = _ := by rw [intervalIntegral.integral_comp_neg g, neg_zero]
  have hi : (∫ t in (0 : ℝ)..0.8, g t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 0.8)]
    exact hz
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-1) 0)
    (hg.intervalIntegrable 0 1), ← hr, ← two_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 0.8)
      (hg.intervalIntegrable 0.8 1), hi, zero_add]

/-- Bound the two signed caps by a single weighted integral on the positive cap. -/
theorem self_xy_cap_height (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, 2 * max (1 - Real.sqrt (1 - t ^ 2) / 0.6) 0 ∂ν) ≤
      15 / (4 * 0.8) * (∫ z in (0.8 : ℝ)..1,
        z * (1 - z ^ 2) ^ 2 * (1 - Real.sqrt (1 - z ^ 2) / 0.6)) := by
  intro ν
  let f := fun z : ℝ => 1 - Real.sqrt (1 - z ^ 2) / 0.6
  let g := fun z : ℝ => (1 - z ^ 2) ^ 2 * (2 * max (f z) 0)
  let h := fun z : ℝ => z * (1 - z ^ 2) ^ 2 * f z
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have ch : Continuous h := by unfold h; fun_prop
  have he (z : ℝ) : g (-z) = g z := by simp only [g, f, neg_sq]
  have hz (z : ℝ) (h₀ : z ∈ Icc (0 : ℝ) 0.8) : g z = 0 := by
    have hf : f z ≤ 0 := by
      unfold f
      rw [sub_nonpos, le_div_iff₀ (by norm_num), one_mul]
      exact Real.le_sqrt_of_sq_le (by linarith only [pow_le_pow_left₀ h₀.1 h₀.2 2])
    unfold g
    rw [max_eq_right hf, mul_zero, mul_zero]
  have hi : (∫ z in (0.8 : ℝ)..1, 0.4 * g z) ≤ ∫ z in (0.8 : ℝ)..1, h z := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul cg).intervalIntegrable _ _) (ch.intervalIntegrable _ _) ?_
    intro z h₀
    have hf : 0 ≤ f z := by
      unfold f
      rw [sub_nonneg, div_le_iff₀ (by norm_num), one_mul]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,
        by linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.8) h₀.1 2]⟩
    unfold g h
    rw [max_eq_left hf]
    linarith only [mul_le_mul_of_nonneg_right h₀.1 (mul_nonneg (sq_nonneg (1 - z ^ 2)) hf)]
  rw [intervalIntegral.integral_const_mul] at hi
  unfold ν
  rw [self_signed_law a ha, self_signed_density, xy_cap_even cg he hz,
    show 15 / (4 * (0.8 : ℝ)) = 75 / 16 by norm_num]
  change 15 / 16 * (2 * ∫ z in (0.8 : ℝ)..1, g z) ≤ 75 / 16 * ∫ z in (0.8 : ℝ)..1, h z
  linarith only [hi]

end HarmonicMap
