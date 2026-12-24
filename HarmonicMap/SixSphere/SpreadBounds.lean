module

public import HarmonicMap.Sphere.PowerFormComparison
public import HarmonicMap.SixSphere.LengthCertificates
public import HarmonicMap.Defs.SixSphereMoments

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

/-- `(x_i - 1)² ≤ 6 d` for the spread `d` (`main.tex` line 3690). -/
theorem sub_one_sq_le_six_mul_spread {x : Fin 7 → ℝ} (hsum : ∑ i, x i = 7) (i : Fin 7) :
    (x i - 1) ^ 2 ≤ 6 * spread x := by
  set c := (x i - 1) / 6 with hc
  have hp0 : ∑ j, (x j - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have key : (x i - 1 + c) ^ 2 ≤ ∑ j, (x j - 1 + c) ^ 2 :=
    Finset.single_le_sum (f := fun j => (x j - 1 + c) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hexp : ∑ j, (x j - 1 + c) ^ 2 = (∑ j, (x j - 1) ^ 2) + 7 * c ^ 2 := by
    have hterm : ∀ j, (x j - 1 + c) ^ 2 = (x j - 1) ^ 2 + 2 * c * (x j - 1) + c ^ 2 :=
      fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp0, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hsp : ∑ j, (x j - 1) ^ 2 = 7 * spread x := by unfold spread; field_simp
  rw [hexp, hsp] at key
  rw [hc] at key
  nlinarith [key]

/-- Elementary bounds on the power sums for `-1 ≤ p_i ≤ b` (`main.tex` line 3695). -/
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
