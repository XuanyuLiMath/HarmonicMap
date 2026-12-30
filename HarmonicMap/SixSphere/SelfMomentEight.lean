module

public import HarmonicMap.SixSphere.SelfMomentEightRow
public import HarmonicMap.SixSphere.SelfMomentEightMean
import Mathlib.Tactic.Positivity

/-!
# Lower bound from the leading pairings

III.3E.4, `main.tex` lines 13341–13371. The signed moment term
is added to the even polynomial. The last square in (M.8) comes
from the reverse triangle inequality for the original mean.
-/

open Finset

public section

namespace HarmonicMap

/-- Formula (M.8), in the six strong coordinates after the contraction. -/
theorem self_moment_eight (b v M B : Fin 6 → ℝ) {m k ρ o ℓ : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ ℓ)
    (hρ : 1.052 < ρ) (hρ' : ρ < 1.074) (ho : 0.0965 < o) (ho' : o < 0.107)
    (hk : 0.430 < k) (hk' : k < 0.455) (hM : ∀ i, |M i| ≤ 1.30 * m)
    (hB : ∑ i, (B i - k * M i) ^ 2 ≤ (0.80 * m ^ 2) ^ 2) :
    let X := Real.sqrt (∑ i, b i ^ 2)
    let V := Real.sqrt (∑ i, v i ^ 2)
    let μ := fun i => v i - 0.2 * b i
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let c := 7 * Real.sqrt (32 / 2079) / 16
    let P := (1.208 - 0.64 * m + 2.45 * ℓ) * X ^ 2 +
      (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * (∑ i, μ i ^ 2) - 23 / 14 * (∑ i, μ i * b i)
    (1.896 - 0.894 * m - 0.275 * m ^ 2 + 2.45 * ℓ) * X ^ 2 +
        (29.82 - 20.8 * m) * V ^ 2 - (0.27 + 2.70 * m + 6.27 * m ^ 2) * X * V +
        (32.5 * m ^ 2 + 6.72 * ℓ) * (V - 0.2 * X) ^ 2 ≤
      P + ∑ i, (ρ * t i * (22 * μ i / 7 + 4 * b i / 7) -
        2 * t i * M i * μ i + d i * (ρ + M i) * μ i +
        c * (o * (42 * t i - 9 * d i) - B i * (18 * t i + 9 * d i)) * b i) := by
  intro X V μ t d c P
  have he (i) : |B i - k * M i| ≤ 0.80 * m ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (single_le_sum (f := fun j => (B j - k * M j) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans hB
  have h := sum_le_sum (s := univ) fun i _ =>
    self_moment_eight_row (b i) (v i) (M i) (B i) m k ρ o ℓ hm hρ hρ' ho ho' hk hk' (hM i) (he i)
  obtain ⟨hs, hμ⟩ := self_moment_eight_mean b v
  have hx : X ^ 2 = ∑ i, b i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hv : V ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  let K := 0.27 + 2.70 * m + 6.27 * m ^ 2
  let L := 32.5 * m ^ 2 + 6.72 * ℓ
  have hK : 0 ≤ K := by unfold K; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  rw [mul_assoc K X V]
  refine le_trans (add_le_add (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hs hK))
    (mul_le_mul_of_nonneg_left hμ hL)) ?_
  unfold P
  rw [hx, hv]
  simp only [μ, t, d, c, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h ⊢
  exact h

end HarmonicMap
