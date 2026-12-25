module

public import P2.Work_L0d

/-!
# II.C.1: the Jensen bound on the logarithmic derivative

`main.tex` lines 3510–3516 (towards the Chebyshev step).  The tangent–line form of concavity of
`w ↦ w/(1+wt)` gives `∑_k x_k/(1+x_k t) + 2 x_i/(1+x_i t) ≤ 9 μ_i/(1+μ_i t)`, `μ_i = (7+2x_i)/9`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `P'(t) = P(t) · ∑ x_k/(1+x_k t)` (logarithmic derivative of `∏(1+x_k t)`). -/
theorem prodKernel_logDeriv (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 < t) :
    (∑ i, (∏ j ∈ Finset.univ.erase i, (1 + x j * t)) * x i)
      = prodKernel x t * (∑ i, x i / (1 + x i * t)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hd : (1:ℝ) + x i * t ≠ 0 := by
    have : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
    exact this.ne'
  have hfac : prodKernel x t = (1 + x i * t) * ∏ j ∈ Finset.univ.erase i, (1 + x j * t) :=
    (Finset.mul_prod_erase Finset.univ (fun j => 1 + x j * t) (Finset.mem_univ i)).symm
  rw [← mul_div_assoc, eq_div_iff hd, hfac]; ring

/-- **Jensen / tangent–line bound** (`main.tex` line 3516): `S_1(t) ≤ 9 μ_i/(1+μ_i t)`. -/
theorem logDeriv_le (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    (∑ k, x k / (1 + x k * t)) + 2 * (x i / (1 + x i * t))
      ≤ 9 * ((7 + 2 * x i) / 9) / (1 + (7 + 2 * x i) / 9 * t) := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  have hMpos : (0:ℝ) < 1 + μ * t := by nlinarith [mul_nonneg hμpos.le ht]
  -- per-number tangent bound
  have htan : ∀ w : ℝ, 0 ≤ w → w / (1 + w * t) ≤ μ / (1 + μ * t) + (w - μ) / (1 + μ * t) ^ 2 := by
    intro w hw
    have hwt : (0:ℝ) < 1 + w * t := by nlinarith [mul_nonneg hw ht]
    rw [div_add_div _ _ hMpos.ne' (pow_ne_zero 2 hMpos.ne'), div_le_div_iff₀ hwt (by positivity)]
    nlinarith [mul_nonneg ht (sq_nonneg (w - μ)), mul_pos hwt hMpos, hMpos, hwt,
      mul_pos (mul_pos hwt hMpos) hMpos]
  -- the linear terms cancel
  have hzero : (∑ k, (x k - μ)) + 2 * (x i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hsum, hμdef]; ring
  calc (∑ k, x k / (1 + x k * t)) + 2 * (x i / (1 + x i * t))
      ≤ (∑ k, (μ / (1 + μ * t) + (x k - μ) / (1 + μ * t) ^ 2))
          + 2 * (μ / (1 + μ * t) + (x i - μ) / (1 + μ * t) ^ 2) := by
        refine add_le_add (Finset.sum_le_sum (fun k _ => htan (x k) (hx k))) ?_
        linarith [htan (x i) (hx i)]
    _ = 9 * μ / (1 + μ * t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_div]
        have hS : (∑ k, (x k - μ)) = -(2 * (x i - μ)) := by linarith [hzero]
        rw [hS]; field_simp; ring

end HarmonicMap
