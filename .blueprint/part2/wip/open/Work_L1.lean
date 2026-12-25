module

public import P2.Work_L0e

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- **L1** (`main.tex` line 3516): `7 ∫ ξ_i² (1+t·s)^{-9/2} = J(t)/(1 + x_i t) = Z_i(t)`. -/
theorem iKer_moment2 (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t) (i : Fin 7) :
    7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)
      ∂(sphereMeasure (𝔼 6)) = jKer x t / (1 + x i * t) := by
  have h := iKer_ibp hx hsum ht i
  rw [iKer_eq_jKer hx hsum ht] at h
  have hd : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
  rw [eq_div_iff hd.ne']
  linear_combination -h

end HarmonicMap
