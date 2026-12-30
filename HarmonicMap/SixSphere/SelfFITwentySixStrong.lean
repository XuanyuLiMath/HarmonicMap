module

public import HarmonicMap.SixSphere.SelfFICertificateLow
public import HarmonicMap.SixSphere.SelfFICertificateMiddle
public import HarmonicMap.SixSphere.SelfFICertificateHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The three pieces of the price in (FI26)

III.3D.2, `main.tex` lines 13028–13074. The shared endpoints
allow both of the corresponding closed-interval prices.
-/

public section

namespace HarmonicMap

private theorem fi_small_polynomial {m p D : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 0.315)
    (hd : 9.589 ≤ D) :
    0 ≤ (0.1311 * (1 - m) - 0.1288 + 2.327 * m ^ 2) * D -
      (0.708 + 6.72 * p ^ 2) * m ^ 2 := by
  have h₁ : 0 ≤ 0.0023 - 0.1311 * m + 2.18 * m ^ 2 := by
    linarith only [sq_nonneg (m - 0.1311 / (2 * 2.18))]
  have h₂ : 0.708 + 6.72 * p ^ 2 ≤ (2.327 - 2.18) * D := by
    linarith only [pow_le_pow_left₀ hp hp' 2, hd]
  linarith only [mul_nonneg h₁ (le_trans (by norm_num) hd),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg m)]

/-- Either price may be used at a shared endpoint of two consecutive intervals. -/
theorem self_fi_twenty_six_strong {m p c : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : (0.28064 - 0.0365 * p) * p ≤ m)
    (hm' : m ≤ 0.243) (hd : 9.589 ≤ 16.70 - 20.1 * m - 37.7 * m ^ 2)
    (hc : (p ≤ 0.315 ∧ c = 0.1311) ∨
      (0.315 ≤ p ∧ p ≤ 0.90 ∧ c = 0.172 - 0.130 * p) ∨
      (0.90 ≤ p ∧ c = 0.109 - 0.060 * p)) :
    let D := 16.70 - 20.1 * m - 37.7 * m ^ 2
    0 ≤ c ∧ c ≤ 0.1311 ∧
      0.1288 - (2.327 - (0.708 + 6.72 * p ^ 2) / D) * m ^ 2 ≤ c * (1 - m) := by
  intro D
  have h : 0 ≤ c ∧ c ≤ 0.1311 ∧
      0 ≤ (c * (1 - m) - 0.1288 + 2.327 * m ^ 2) * D -
        (0.708 + 6.72 * p ^ 2) * m ^ 2 := by
    rcases hc with ⟨h₁, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, rfl⟩
    · exact ⟨by norm_num, by norm_num, fi_small_polynomial hp h₁ hd⟩
    · refine ⟨by linarith only [h₂], by linarith only [h₁], ?_⟩
      rcases le_total p 0.60 with h₃ | h₃
      · exact le_trans (by norm_num) (self_fi_certificate_low h₁ h₃ hm hm')
      · exact le_trans (by norm_num) (self_fi_certificate_middle h₃ h₂ hm hm')
    · exact ⟨by linarith only [hp'], by linarith only [h₁],
        le_trans (by norm_num) (self_fi_certificate_high h₁ hp' hm hm')⟩
  have hd₀ : 0 < D := lt_of_lt_of_le (by norm_num) hd
  have h₁ := (div_le_iff₀ hd₀).mpr (sub_nonneg.mp h.2.2)
  rw [mul_div_right_comm] at h₁
  exact ⟨h.1, h.2.1, by linarith only [h₁]⟩

end HarmonicMap
