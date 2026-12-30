module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous functions of the squared height

III.1.24, `main.tex` lines 9895–9908. The polynomial moments determine
all continuous test integrals on the unit interval by uniform approximation.
-/

open MeasureTheory Polynomial

public section

namespace HarmonicMap

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ}

private theorem height_poly (hX : Continuous X)
    (h : ∀ n : ℕ, (∫ x, X x ^ n ∂μ) =
      15 / 16 * ∫ t in (-1 : ℝ)..1, (t ^ 2) ^ n * (1 - t ^ 2) ^ 2) (p : ℝ[X]) :
    (∫ x, p.eval (X x) ∂μ) =
      15 / 16 * ∫ t in (-1 : ℝ)..1, p.eval (t ^ 2) * (1 - t ^ 2) ^ 2 := by
  have hi (q : ℝ[X]) : Integrable (fun x => q.eval (X x)) μ :=
    (q.continuous.comp hX).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj (q : ℝ[X]) : IntervalIntegrable
      (fun t : ℝ => q.eval (t ^ 2) * (1 - t ^ 2) ^ 2) volume (-1) 1 :=
    (show Continuous (fun t : ℝ => q.eval (t ^ 2) * (1 - t ^ 2) ^ 2) from
      (q.continuous.comp (continuous_id.pow 2)).mul
        ((continuous_const.sub (continuous_id.pow 2)).pow 2)).intervalIntegrable _ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, add_mul, integral_add (hi p) (hi q),
      intervalIntegral.integral_add (hj p) (hj q), hp, hq, mul_add]
  | monomial n a =>
    simp only [eval_monomial, mul_assoc]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, h]
    ring

/-- A continuous test of the squared height has the proposed marginal integral
as soon as the power moments agree. -/
theorem self_height_transfer (hX : Continuous X) (hx : ∀ x, X x ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ n : ℕ, (∫ x, X x ^ n ∂μ) =
      15 / 16 * ∫ t in (-1 : ℝ)..1, (t ^ 2) ^ n * (1 - t ^ 2) ^ 2)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (X x) ∂μ) = 15 / 16 * ∫ t in (-1 : ℝ)..1, f (t ^ 2) * (1 - t ^ 2) ^ 2 := by
  let L := ∫ x, f (X x) ∂μ
  let J := fun g : ℝ → ℝ => ∫ t in (-1 : ℝ)..1, g (t ^ 2) * (1 - t ^ 2) ^ 2
  let R := 15 / 16 * J f
  change L = R
  by_contra hn
  let ε := |L - R| / 4
  have he : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε he
  have hi (g : ℝ → ℝ) (hg : Continuous g) : Integrable (fun x => g (X x)) μ :=
    (hg.comp hX).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : |(∫ x, p.eval (X x) ∂μ) - L| ≤ ε := by
    unfold L
    rw [← integral_sub (hi _ p.continuous) (hi _ hf), ← Real.norm_eq_abs]
    have h₀ : ∀ᵐ x ∂μ, ‖p.eval (X x) - f (X x)‖ ≤ ε :=
      Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (hp _ (hx x)).le
    simpa using norm_integral_le_of_norm_le_const h₀
  have hj (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable
      (fun t : ℝ => g (t ^ 2) * (1 - t ^ 2) ^ 2) volume (-1) 1 :=
    (show Continuous (fun t : ℝ => g (t ^ 2) * (1 - t ^ 2) ^ 2) from
      (hg.comp (continuous_id.pow 2)).mul
        ((continuous_const.sub (continuous_id.pow 2)).pow 2)).intervalIntegrable _ _
  have hR : |J p.eval - J f| ≤ ε * 2 := by
    unfold J
    rw [← intervalIntegral.integral_sub (hj _ p.continuous) (hj _ hf), ← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_)
      (by norm_num)
    intro x hx'
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx'
    have hm : x ^ 2 ≤ 1 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hx'.1.le) (sub_nonneg.mpr hx'.2)]
    rw [← sub_mul, Real.norm_eq_abs, abs_mul,
      show |(1 - x ^ 2) ^ 2| = (1 - x ^ 2) ^ 2 from abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (by linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hm),
        sq_nonneg x] : (1 - x ^ 2) ^ 2 ≤ 1)).trans (hp _ ⟨sq_nonneg x, hm⟩).le
  rw [height_poly hX h] at hL
  change |15 / 16 * J p.eval - L| ≤ ε at hL
  have hε : |L - 15 / 16 * J f| = 4 * ε := by unfold ε R; ring
  rcases abs_cases (L - 15 / 16 * J f) with ha | ha <;>
    linarith only [hε, ha.1, (abs_le.mp hL).1, (abs_le.mp hL).2,
      (abs_le.mp hR).1, (abs_le.mp hR).2, he]

end HarmonicMap
