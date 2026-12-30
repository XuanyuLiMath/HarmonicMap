module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scalar bound for the cost of the strong correction

III.2B.2, `main.tex` lines 11062–11088. Compare the square roots to
move to the upper endpoint, then use the lower chord from (JC).
The excess of `s D` over one controls the term involving the last axis.
-/

public section

namespace HarmonicMap

private theorem jc_scalar_endpoint {s x y : ℝ} (hs : 0.938 < s) (hx : 0.56 ≤ x)
    (hy : 1.16 ≤ y) (hxy : 2.31 ≤ x + y) (h : x ≤ y) :
    5.725 * s * x - 76.25 / 7 * Real.sqrt (s * x) ≤
      5.725 * s * y - 76.25 / 7 * Real.sqrt (s * y) := by
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hy₀ : 0 ≤ y := by linarith only [hy]
  let t := Real.sqrt (s * x)
  let u := Real.sqrt (s * y)
  have ht : 0.72 ≤ t := Real.le_sqrt_of_sq_le (by
    linarith only [hs, mul_le_mul_of_nonneg_left hx hs₀])
  have hu : 1.04 ≤ u := Real.le_sqrt_of_sq_le (by
    linarith only [hs, mul_le_mul_of_nonneg_left hy hs₀])
  have he : t ^ 2 = s * x := Real.sq_sqrt (mul_nonneg hs₀ hx₀)
  have hf : u ^ 2 = s * y := Real.sq_sqrt (mul_nonneg hs₀ hy₀)
  have hm : t ≤ u := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hs₀)
  have hsum : 1.91 ≤ t + u := by
    apply (sq_le_sq₀ (by norm_num) (by linarith only [ht, hu])).mp
    linarith only [he, hf, hs, mul_le_mul_of_nonneg_left hxy hs₀,
      mul_le_mul ht hu (by norm_num) (by linarith only [ht])]
  have hc : 0 ≤ 5.725 * (t + u) - 76.25 / 7 := by linarith only [hsum]
  linarith only [he, hf, mul_nonneg (sub_nonneg.mpr hm) hc]

private theorem jc_scalar_chord {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.243) :
    let D := 1.044 - 0.29 * a ^ 2
    let y := 7 / 6 + 2.416 * a
    let L := 1.1036 + 0.980 * a
    L ^ 2 ≤ D * y ∧ 41.50629 * D + 5.725 * y - 38.407 + 0.20028 ≤ 76.25 / 7 * L := by
  intro D y L
  unfold D y L
  constructor
  · linarith only [ha, mul_nonneg ha (sub_nonneg.mpr ha'),
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha')]
  · have hp : -0.215 + 3.16 * a - 12.03 * a ^ 2 ≤ 0 := by
      linarith only [sq_nonneg (24.06 * a - 3.16)]
    linarith only [hp, ha, sq_nonneg a]

/-- The cost in (JC) is bounded by 9.14 for every admissible strong diagonal.
Keeping the excess in (G16) makes the given upper bound on l redundant. -/
theorem self_jc_scalar {s l a x : ℝ} (hs : 0.938 < s) (hs' : s ≤ 1)
    (hl : 0 ≤ l) (_hl' : l ≤ 0.10) (ha : 0 ≤ a) (ha' : a ≤ 0.243)
    (hd : 1 ≤ s * (1.044 - 0.29 * a ^ 2 - 0.060 * l))
    (hx : 1.15 - 2.416 * a ≤ x) (hx' : x ≤ 7 / 6 + 2.416 * a) :
    12.23929 + 5.725 * s * x - (76.25 / 7) * Real.sqrt (s * x) +
      38.407 * (1 - s) + 0.20028 * s + 0.13215 * s * l ≤ 9.14 := by
  let D := 1.044 - 0.29 * a ^ 2
  let y := 7 / 6 + 2.416 * a
  let L := 1.1036 + 0.980 * a
  let u := Real.sqrt (s * y)
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have hy : 1.16 ≤ y := by unfold y; linarith only [ha]
  have hy₀ : 0 ≤ y := by linarith only [hy]
  have hxy := jc_scalar_endpoint hs (show 0.56 ≤ x by linarith only [hx, ha']) hy
    (by unfold y; linarith only [hx]) hx'
  have hsl : 0.060 * s * l ≤ s * D - 1 := by unfold D; linarith only [hd]
  have hD : 1 ≤ s * D := by linarith only [hsl, mul_nonneg hs₀ hl]
  have hD₀ : 0 ≤ s * D := zero_le_one.trans hD
  have hu : u ≤ 1.4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hy' : y ≤ 1.76 := by unfold y; linarith only [ha']
    linarith only [hy', mul_le_mul_of_nonneg_right hs' hy₀]
  obtain ⟨hL, hp⟩ : L ^ 2 ≤ D * y ∧
      41.50629 * D + 5.725 * y - 38.407 + 0.20028 ≤ 76.25 / 7 * L :=
    jc_scalar_chord ha ha'
  have hroot : s * L ≤ s * D * u := by
    have hL₀ : 0 ≤ L := by unfold L; positivity
    have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
    apply (sq_le_sq₀ (mul_nonneg hs₀ hL₀) (mul_nonneg hD₀ hu₀)).mp
    have h₁ : (s * L) ^ 2 ≤ s * D * u ^ 2 := by
      rw [show u ^ 2 = s * y from Real.sq_sqrt (mul_nonneg hs₀ hy₀)]
      linarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg s)]
    rw [mul_pow (s * D)]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hD hD₀]) (sq_nonneg u))
  linarith only [hxy, hroot, hsl, hD, mul_le_mul_of_nonneg_left hp hs₀,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hD)]

end HarmonicMap
