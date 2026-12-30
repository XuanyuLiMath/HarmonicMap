module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The degree-two interactions on the last five intervals

III.4E.4, `main.tex` lines 15515–15540. Normalize the squared multiplier
by its row bound A. The resulting parameter u lies between zero and σ,
so replacing σ by u in the variable denominators gives upper bounds.
-/

public section

namespace HarmonicMap

/-- Apply the even supremum estimate with the constant denominator h. -/
theorem self_wd_late_even {N σ D G A e h z : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ σ) (ha : 0 < A)
    (hA : N ≤ A * σ) (hG : e * N ≤ G * σ) (hD : z ≤ D)
    (ht : ∀ u : ℝ, 0 ≤ u →
      (0.05625 * A) * u / (12.35 + 7.5 * u) - (A * (e - 5 / (96 * h))) * u ≤ z + 2.35) :
    0.05625 * N / (12.35 + 7.5 * σ) + 5 * N / (96 * h) - G * σ ≤ D + 2.35 := by
  let u := N / A
  have hu : 0 ≤ u := div_nonneg hN ha.le
  have hv : u ≤ σ := (div_le_iff₀ ha).mpr (hA.trans_eq (mul_comm _ _))
  have hn : A * u = N := mul_div_cancel₀ _ ha.ne'
  have ht' := ht u hu
  rw [mul_assoc _ A u, hn, mul_comm A (e - 5 / (96 * h)), mul_assoc _ A u, hn,
    sub_mul, div_mul_eq_mul_div] at ht'
  have hq : 0.05625 * N / (12.35 + 7.5 * σ) ≤ 0.05625 * N / (12.35 + 7.5 * u) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hv]) (by positivity)
  linarith only [ht', hq, hG, hD]

/-- Apply the odd supremum estimate after bounding the first fraction uniformly. -/
theorem self_wd_late_odd {N σ D G A f p d z : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ σ) (ha : 0 < A)
    (hA : N ≤ A * σ) (hp : 0 < p) (hd : 0 ≤ d) (hG : f * N ≤ G * σ) (hD : z ≤ D)
    (ht : ∀ u : ℝ, 0 ≤ u →
      (5 * A / 96) * u / (p + d * u) - (A * f) * u ≤ z + 2.35 - 0.05625 * A / 29.5) :
    0.05625 * N / (12.35 + 29.5 * σ) + 5 * N / (96 * (p + d * σ)) - G * σ ≤ D + 2.35 := by
  let u := N / A
  have hu : 0 ≤ u := div_nonneg hN ha.le
  have hv : u ≤ σ := (div_le_iff₀ ha).mpr (hA.trans_eq (mul_comm _ _))
  have hn : A * u = N := mul_div_cancel₀ _ ha.ne'
  have ht' := ht u hu
  rw [div_mul_eq_mul_div, mul_assoc 5 A u, hn, div_div, mul_comm A f, mul_assoc f A u, hn] at ht'
  have h₁ : 0.05625 * N / (12.35 + 29.5 * σ) ≤ 0.05625 * A / 29.5 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [ha, hA]
  have h₂ : 5 * N / (96 * (p + d * σ)) ≤ 5 * N / (96 * (p + d * u)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hv hd]
  linarith only [ht', h₁, h₂, hG, hD]

end HarmonicMap
