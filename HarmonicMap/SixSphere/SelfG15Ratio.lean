module

public import HarmonicMap.SixSphere.SelfEA

/-!
# The six-axis pair ratio for (J10)

III.1.23, `main.tex` lines 9554–9557. Apply (EA6) at the centered
variance bound of (G14), dividing by the mass only when it is positive.
-/

open Finset

public section

namespace HarmonicMap

/-- The weighted average of the first six pair ratios is at least `0.84`. -/
theorem self_g_fifteen_ratio {x : Fin 6 → ℝ} {y v : ℝ}
    (hs : ∑ i, x i = 6 * y) (hv : ∑ i, (x i - y) ^ 2 = 7 * v)
    (hy : 1.15 ≤ y) (hv₀ : 0 < v) (hv' : v ≤ 0.059) :
    0.84 ≤ (∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2)) /
      (42 * v) := by
  let t := Real.sqrt (35 * v / 6) / y
  have hy₀ : 0 < y := by linarith only [hy]
  have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) hy₀.le
  have ht' : t ≤ 0.511 := by
    unfold t
    rw [div_le_iff₀ hy₀, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    linarith only [hv', hy, sq_nonneg (y - 1.15)]
  have hratio : 0.84 ≤ 4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2 := by
    rw [le_div_iff₀ (pow_pos (by linarith only [ht']) _)]
    linarith only [ht', mul_nonneg ht (sub_nonneg.mpr ht')]
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 42 * v)).trans
    (self_ea_six hy₀ hs hv (by change t < 1; linarith only [ht']))

end HarmonicMap
