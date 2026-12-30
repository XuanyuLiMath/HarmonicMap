module

public import HarmonicMap.SixSphere.SelfFITwentySixStrong
public import HarmonicMap.SixSphere.SelfFITwentySixWeak
public import HarmonicMap.SixSphere.SelfFITwentySixPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two coefficient bounds in the scaled spherical comparison

III.3D.2, `main.tex` lines 13028–13074. Separate the estimate for
the weak linear mass from the one for the full linear norm. The
latter can be applied to either choice at a shared endpoint.
-/

public section

namespace HarmonicMap

/-- Conversion of the width estimates in (RE14) to those for (FI26). -/
theorem self_fi_twenty_six_width {p ℓ m : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : ℓ ≤ 0.10)
    (h₁ : (0.2827 - 0.0339 * p - 0.0026 * p ^ 2 - 0.0206 * ℓ) * p ≤ m)
    (h₂ : m ≤ (0.290 + 0.0344 * p) * p) :
    (0.28064 - 0.0365 * p) * p ≤ m ∧ m ≤ 0.325 * p := by
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hp) h₁
    linarith only [hl, mul_nonneg hp (sub_nonneg.mpr hp')]
  · exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hp']) hp)

/-- (FI26) with the right hand side of (FI4) as input. -/
theorem self_fi_twenty_six_sum {s m p l η c w K X : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hl : 0 ≤ l)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (h₁ : (0.28064 - 0.0365 * p) * p ≤ m) (h₂ : m ≤ 0.325 * p)
    (hη : |η| ≤ 0.48) (hw' : w ≤ 0.025)
    (hc : (p ≤ 0.315 ∧ c = 0.1311) ∨
      (0.315 ≤ p ∧ p ≤ 0.90 ∧ c = 0.172 - 0.130 * p) ∨
      (0.90 ≤ p ∧ c = 0.109 - 0.060 * p))
    (h : let D := 16.70 - 20.1 * m - 37.7 * m ^ 2
         K + w * X ≤ 0.1288 * s + (0.0386 + 1.01 * m ^ 2) * l +
          s * m ^ 2 * (-2.836 + 18.8 * w + (0.708 + 6.72 * p ^ 2) / D +
            (0.037 + 8.4 * w - 2.788 / D) * η + 0.0002)) :
    c ≤ 0.1311 ∧ ∀ a : ℝ, 0 < a →
      a / (1 - m) * (K + w * X) ≤ a * (c + l * min 0.130 (0.039 + 0.017 * p + 0.153 * p ^ 2)) := by
  let D := 16.70 - 20.1 * m - 37.7 * m ^ 2
  let Y := min 0.130 (0.039 + 0.017 * p + 0.153 * p ^ 2)
  have hd : 9.589 ≤ D := by
    unfold D
    linarith only [hm', pow_le_pow_left₀ hm hm' 2]
  have hd' : D ≤ 16.70 := by unfold D; linarith only [hm, sq_nonneg m]
  have hm₁ : 0 < 1 - m := by linarith only [hm']
  obtain ⟨hc₀, hc₁, hc₂⟩ := self_fi_twenty_six_strong hp hp' h₁ hm' hd hc
  have hi := self_fi_twenty_six_price (p := p) hs hm hw' hη hd hd'
  have hs₀ := (mul_le_mul_of_nonneg_left hc₂ hs).trans
    (mul_le_of_le_one_left (mul_nonneg hc₀ hm₁.le) hs')
  have hy := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hm₁).mp (self_fi_twenty_six_weak hm hm' hp h₂)) hl
  have hab : K + w * X ≤ (c + l * Y) * (1 - m) := by
    unfold Y
    dsimp only [D] at h hi hs₀
    linarith only [h, hi, hs₀, hy]
  refine ⟨hc₁, fun a ha => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hm₁).mpr hab) ha.le

end HarmonicMap
