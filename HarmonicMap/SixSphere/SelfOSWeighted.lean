module

public import HarmonicMap.SixSphere.SelfXOCauchy
public import HarmonicMap.SixSphere.SelfGapRadius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A centered multiplier on an odd profile

III.5F.4 of `main.tex`. Center the mixed entry at any
constant, using orthogonality to the leading mode. Only the
remainder square needs a pointwise bound.
-/

open MeasureTheory

public section

namespace HarmonicMap

private theorem os_covariance {ν : Measure ℝ} {W e R : ℝ → ℝ}
    (he : MemLp e 2 ν) (hr : MemLp R 2 ν) (hw : AEStronglyMeasurable W ν)
    {c κ : ℝ} (hk : 0 ≤ κ)
    (hi : Integrable (fun t => e t ^ 2 * (W t - c) ^ 2) ν)
    (hm : (∫ t, e t ^ 2 * (W t - c) ^ 2 ∂ν) ≤ κ ^ 2) :
    let Z := fun t => e t * (W t - c) * R t
    Integrable Z ν ∧ |∫ t, Z t ∂ν| ≤ κ * Real.sqrt (∫ t, R t ^ 2 ∂ν) := by
  intro Z
  have ha : MemLp (fun t => e t * (W t - c)) 2 ν := by
    apply (memLp_two_iff_integrable_sq
      (he.aestronglyMeasurable.mul (hw.sub aestronglyMeasurable_const))).2
    simpa only [Pi.mul_apply, Pi.sub_apply, mul_pow] using hi
  have hz : Integrable Z ν := ha.integrable_mul hr
  have h := self_xo_cauchy hi hr.integrable_sq hz (Filter.Eventually.of_forall fun t =>
    ⟨by positivity, sq_nonneg _, by unfold Z; simp only [mul_pow, le_refl]⟩)
  have h₀ : 0 ≤ ∫ t, R t ^ 2 ∂ν := integral_nonneg fun t => sq_nonneg _
  refine ⟨hz, (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_⟩
  rw [sq_abs, mul_pow, Real.sq_sqrt h₀]
  exact h.trans (mul_le_mul_of_nonneg_right hm h₀)

/-- Lower bound on a weighted square for a projected profile and its remainder. -/
theorem self_os_weighted {ν : Measure ℝ} {W e R f : ℝ → ℝ}
    (he : MemLp e 2 ν) (hr : MemLp R 2 ν) (hw : AEStronglyMeasurable W ν)
    {c κ : ℝ} (hk : 0 ≤ κ)
    (hi : Integrable (fun t => e t ^ 2 * (W t - c) ^ 2) ν)
    (hm : (∫ t, e t ^ 2 * (W t - c) ^ 2 ∂ν) ≤ κ ^ 2)
    (iw : Integrable (fun t => e t ^ 2 * W t) ν)
    (ifw : Integrable (fun t => W t * f t ^ 2) ν)
    (ho : (∫ t, e t * R t ∂ν) = 0)
    {b : ℝ} (hf : ∀ t, f t = b * e t + R t)
    {k l : ℝ} (hl : ∀ᵐ t ∂ν, l ≤ k * W t) :
    let X := ∫ t, R t ^ 2 ∂ν
    k * b ^ 2 * (∫ t, e t ^ 2 * W t ∂ν) + l * X -
      2 * |k| * κ * |b| * Real.sqrt X ≤ k * (∫ t, W t * f t ^ 2 ∂ν) := by
  intro X
  let Z := fun t => e t * (W t - c) * R t
  obtain ⟨iz, hz⟩ := os_covariance he hr hw hk hi hm
  change Integrable Z ν at iz
  change |∫ t, Z t ∂ν| ≤ κ * Real.sqrt X at hz
  let A := fun t => k * b ^ 2 * (e t ^ 2 * W t) + l * R t ^ 2
  let D := fun t => 2 * k * b * Z t + 2 * k * b * c * (e t * R t)
  have ia : Integrable A ν := (iw.const_mul _).add (hr.integrable_sq.const_mul _)
  have iE : Integrable (fun t => e t * R t) ν := he.integrable_mul hr
  have id' : Integrable D ν := (iz.const_mul _).add (iE.const_mul _)
  have h : (∫ t, A t + D t ∂ν) ≤ ∫ t, k * (W t * f t ^ 2) ∂ν := by
    refine integral_mono_ae (ia.add id') (ifw.const_mul k) ?_
    filter_upwards [hl] with t ht
    unfold A D Z
    rw [hf]
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (R t))]
  rw [integral_add ia id'] at h
  unfold A D at h
  rw [integral_add (iw.const_mul _) (hr.integrable_sq.const_mul _),
    integral_add (iz.const_mul _) (iE.const_mul _)] at h
  simp only [integral_const_mul, ho, mul_zero, add_zero] at h
  have hu := neg_abs_le (k * b * (∫ t, Z t ∂ν))
  rw [abs_mul, abs_mul] at hu
  have ha := mul_le_mul_of_nonneg_left hz (show 0 ≤ |k| * |b| by positivity)
  unfold X at ha ⊢
  linarith only [h, ha, hu]

end HarmonicMap
