module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Coefficients of the even moment estimate

III.3E.2, `main.tex` lines 13134–13208. The interpolation parameter
determines the cost of the fourth projection. Normalize the zonal
amplitude by √(3/16) before comparing the two quadratic forms.
-/

public section

namespace HarmonicMap

/-- The interpolation weights and the three remaining rates in (M.2). -/
theorem self_moment_two_rates {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243) :
    let θ := 0.60 + 0.82 * m
    let K := 27.636 + 20.5 * m
    0 < θ ∧ θ ≤ 1 ∧ 17.5 + 6 * m ≤ 36 * (1 - m) + K * (1 - 1 / θ) ∧
      6.72 ≤ 8.88 * (1 - m) ∧ 0.757 ≤ 1 - m := by
  intro θ K
  have hθ : 0 < θ := by unfold θ; positivity
  refine ⟨hθ, by unfold θ; linarith only [hm'], ?_, by linarith only [hm'],
    by linarith only [hm']⟩
  rw [mul_sub K, mul_one, ← mul_div_assoc, mul_one, ← add_sub_assoc,
    le_sub_comm, div_le_iff₀ hθ]
  unfold θ K
  linarith only [hm, mul_nonneg hm (sub_nonneg.mpr hm')]

/-- The zonal square and its mixed term after interpolation in (M.2). -/
theorem self_moment_two_mix {m ℓ X Q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hl : 0 ≤ ℓ) (_hl' : ℓ ≤ 0.10) (hx : 0 ≤ X) (hq : 0 ≤ Q) :
    let P := Real.sqrt (3 / 16) * X
    let θ := 0.60 + 0.82 * m
    (1.208 - 0.64 * m + 2.45 * ℓ) * X ^ 2 - 5.9 * m * X * Q ≤
      θ * ((4.8 + 15 * ℓ) * P ^ 2 - 12.4 * m * P * Q) +
      (1 - θ) * ((8.916 + 10.24 * ℓ) * P ^ 2 - 15.4 * m * P * Q) := by
  intro P θ
  have hc : 1.208 - 0.64 * m + 2.45 * ℓ ≤
      (θ * (4.8 + 15 * ℓ) + (1 - θ) * (8.916 + 10.24 * ℓ)) * (3 / 16) := by
    unfold θ
    linarith only [hm, hl, mul_nonneg hm hl]
  have hd : (θ * 12.4 + (1 - θ) * 15.4) * Real.sqrt (3 / 16) ≤ 5.9 := by
    have hθ : θ ≤ 1 := (self_moment_two_rates hm hm').2.1
    have h₀ : 0 ≤ θ * 12.4 + (1 - θ) * 15.4 := by linarith only [hθ]
    have h₁ : θ * 12.4 + (1 - θ) * 15.4 ≤ 13.6 := by unfold θ; linarith only [hm]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [pow_le_pow_left₀ h₀ h₁ 2]
  unfold P
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg X),
    mul_le_mul_of_nonneg_right hd (mul_nonneg (mul_nonneg hm hx) hq)]

end HarmonicMap
