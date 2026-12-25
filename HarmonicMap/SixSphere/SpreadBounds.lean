module

public import HarmonicMap.Sphere.PowerFormComparison
public import HarmonicMap.SixSphere.LengthCertificates
public import HarmonicMap.Defs.SixSphereMoments
public import HarmonicMap.SixSphere.SpreadBasic

/-!
# Power sums of the numbers `x_i`

`main.tex` lines 3685–3700: bounds for `x_i - 1` and for the sums `∑ (x_i - 1)³`, `∑ (x_i - 1)⁴` in
terms of the spread `d`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- Elementary bounds on the power sums for `-1 ≤ p_i ≤ b` (`main.tex` lines 3700–3703). -/
theorem power_sums_bounds {p : Fin 7 → ℝ} {b : ℝ} (h1 : ∀ i, -1 ≤ p i) (hb : ∀ i, p i ≤ b) :
    -(∑ i, p i ^ 2) ≤ ∑ i, p i ^ 3 ∧ ∑ i, p i ^ 3 ≤ b * ∑ i, p i ^ 2 ∧
      ∑ i, p i ^ 4 ≤ (b - 1) * ∑ i, p i ^ 3 + b * ∑ i, p i ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : 0 ≤ ∑ i, (p i ^ 3 + p i ^ 2) :=
      Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (p i), h1 i]
    rw [Finset.sum_add_distrib] at h
    linarith
  · have h : 0 ≤ ∑ i, (b * p i ^ 2 - p i ^ 3) :=
      Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (p i), hb i]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    linarith
  · have h : 0 ≤ ∑ i, ((b - 1) * p i ^ 3 + b * p i ^ 2 - p i ^ 4) :=
      Finset.sum_nonneg fun i _ => by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (p i)) (by linarith [h1 i] : (0:ℝ) ≤ p i + 1))
          (by linarith [hb i] : (0:ℝ) ≤ b - p i)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    linarith

end HarmonicMap
