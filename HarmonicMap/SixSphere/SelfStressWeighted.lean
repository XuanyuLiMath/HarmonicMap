module

public import HarmonicMap.SixSphere.CoreIntegrals
import HarmonicMap.SixSphere.DegreeCoupling

/-!
# The weighted even mass of the full stress variation

In `main.tex` III.1.16, lines 8271–8279 and 8355–8390, retain the
quadratic diagonal term and every adjacent pairing. The largest axis
bounds the diagonal terms of degrees four and higher.
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝕊" => sphere (0 : 𝔼) 1

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

private theorem stress_weighted_lower (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (j : ℕ) :
    (1 - x 0) * degreeMass u j ≤ weightedMass u j := by
  have hx := (frame_weights hF hs).1 0
  have hζ (ξ : 𝕊) : 1 - x 0 ≤ lengthDefect u ξ ∧ ‖lengthDefect u ξ‖ ≤ 1 + x 0 := by
    have h := normSq_normalizedHarmonic_le hF hs (ξ : 𝔼)
    rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, mul_one] at h
    rw [lengthDefect, Real.norm_eq_abs, abs_le]
    exact ⟨sub_le_sub_left h _, by linarith only [h],
      by linarith only [hx, sq_nonneg ‖normalizedHarmonic u ξ‖]⟩
  have hc : Continuous fun ξ : 𝕊 => lengthDefect u ξ :=
    continuous_const.sub
      (((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm.pow 2)
  obtain ⟨hi, he⟩ := integral_normSq_harmonicPart u j
  have hi' : Integrable (fun ξ : 𝕊 => lengthDefect u ξ * ‖harmonicPart u j ξ‖ ^ 2) μ :=
    hi.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => (hζ ξ).2)
  rw [degreeMass_eq_sum_normSq, ← he, ← integral_const_mul, weightedMass]
  exact integral_mono (hi.const_mul _) hi' fun ξ =>
    mul_le_mul_of_nonneg_right (hζ ξ).1 (sq_nonneg _)

/-- The lower bound on the weighted even mass with the mean pairing separated. -/
theorem self_stress_weighted (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    let V := normalizedHarmonic u
    2 * weightedPair u 0 + D.t * (4 / 11 * (1 - D.θ) * D.q 2 - (x 0 - 1) * D.U +
        2 * (∑' i : ℕ, D.N (2 * i + 2))) ≤
      ∫ ξ, (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ := by
  intro D V
  have hx := (frame_weights hF hs).1 0
  have ht0 : D.t ≠ 0 := (sub_pos.mpr ht).ne'
  obtain ⟨sn, sm, sp⟩ := summable_even_weight hu hF hs hx (w := fun _ => 1) (C := 1)
    fun i => by
      have hl : 0 ≤ sphericalEigenvalue 6 (2 * i) := by
        unfold sphericalEigenvalue
        push_cast
        nlinarith
      rw [abs_one]
      linarith only [hl]
  simp only [one_mul] at sn sm sp
  have htail := (((summable_nat_add_iff 2).mpr sn).mul_left (1 - x 0)).tsum_le_tsum
    (fun i => stress_weighted_lower hF hs (2 * (i + 2))) ((summable_nat_add_iff 2).mpr sm)
  have hsum := (hasSum_even_weighted hu hF hs).tsum_eq
  rw [sm.tsum_add (sp.mul_left 2), tsum_mul_left, ← sm.sum_add_tsum_nat_add 2,
    ← sp.sum_add_tsum_nat_add 1] at hsum
  have h₄ (i : ℕ) : 2 * (i + 2) = 2 * i + 4 := by ring
  have h₂ (i : ℕ) : 2 * (i + 1) = 2 * i + 2 := by ring
  simp only [h₄, tsum_mul_left] at htail
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₄, h₂, mul_zero,
    (weighted_degree_zero hu hF hs).1, theta_mul_mass hF hs ht hx] at hsum
  have hq : D.t * D.q 2 = degreeMass u 2 := by
    rw [show D.q 2 = degreeMass u 2 / D.t from sixHarmonics_q (by norm_num), mul_div_cancel₀ _ ht0]
  have hU : D.t * D.U = ∑' i : ℕ, degreeMass u (2 * i + 4) := by
    rw [SixHarmonics.U, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [show D.q (2 * i + 4) = degreeMass u (2 * i + 4) / D.t from
      sixHarmonics_q (by omega), mul_div_cancel₀ _ ht0]
  have hN : D.t * (∑' i : ℕ, D.N (2 * i + 2)) = ∑' i : ℕ, weightedPair u (2 * i + 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [show D.N (2 * i + 2) = weightedPair u (2 * i + 2) / D.t from
      (sixHarmonics_MN (by omega)).2, mul_div_cancel₀ _ ht0]
  rw [mul_add D.t, mul_sub D.t, mul_left_comm D.t _ (D.q 2), hq,
    mul_left_comm D.t _ D.U, hU, mul_left_comm D.t 2, hN]
  change _ ≤ ∫ ξ, lengthDefect u ξ * ‖evenPart u ξ‖ ^ 2 ∂μ
  rw [← hsum]
  unfold D
  linarith only [htail]

end HarmonicMap
