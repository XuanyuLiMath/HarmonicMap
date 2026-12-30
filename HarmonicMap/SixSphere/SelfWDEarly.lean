module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to the six cubics for (4E.1)

III.4E.4 of `main.tex`. We write N for the squared norm of the
adjacent multiplier and t for N/B. There is no division by N
or by the spread σ, both of which may vanish.
-/

public section

namespace HarmonicMap

/-- A cubic test for either parity on each of the first three rows of (WJ3). -/
theorem self_wd_early {N σ D G P A B d k w c h g : ℝ}
    (hN : 0 ≤ N) (hP : P ≤ 1) (ha : 0 < A) (hb : 0 < B)
    (hk : 0 ≤ k) (hw : 0 ≤ w) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hA : N ≤ A * σ) (hB : N ≤ B * P) (hG : g ≤ G) (hD : d + k * P + w * P ^ 2 ≤ D)
    (ht : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 ≤ (12.35 + c * (B * t / A)) *
        (d + 2.35 + (k + g * B / A - 5 * B / (96 * h)) * t + w * t ^ 2) - 0.05625 * B * t) :
    0.05625 * N / (12.35 + c * σ) + 5 * N / (96 * h) - G * σ ≤ D + 2.35 := by
  let t := N / B
  have ht₀ : 0 ≤ t := div_nonneg hN hb.le
  have htp : t ≤ P := (div_le_iff₀ hb).mpr (by rw [mul_comm]; exact hB)
  have he : B * t = N := mul_div_cancel₀ N hb.ne'
  have hu : N / A ≤ σ := (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact hA)
  have hz : 0 < 12.35 + c * (N / A) := by positivity
  have hq := ht t ht₀ (htp.trans hP)
  rw [mul_assoc 0.05625, he] at hq
  have h₁ : 0.05625 * N / (12.35 + c * σ) ≤
      d + 2.35 + (k + g * B / A - 5 * B / (96 * h)) * t + w * t ^ 2 := by
    refine le_trans (div_le_div_of_nonneg_left (by positivity) hz
      (add_le_add_right (mul_le_mul_of_nonneg_left hu hc) _)) ?_
    rw [div_le_iff₀ hz, mul_comm _ (12.35 + _)]
    exact sub_nonneg.mp hq
  have h₂ : d + k * t + w * t ^ 2 ≤ D :=
    le_trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left htp hk) _)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ htp 2) hw)) hD
  have h₃ : g * B / A * t ≤ G * σ := calc
    _ = g * (B * t / A) := by ring
    _ ≤ G * σ := by
      rw [he]
      exact mul_le_mul hG hu (by positivity) (hg.trans hG)
  have h₄ : 5 * B / (96 * h) * t = 5 * N / (96 * h) := by
    rw [← he]
    ring
  linarith only [h₁, h₂, h₃, h₄]

end HarmonicMap
