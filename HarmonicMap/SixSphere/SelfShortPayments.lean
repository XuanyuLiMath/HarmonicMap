module

public import HarmonicMap.SixSphere.SelfShortLeading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Absorbing the degree-two losses on the shorter interval

III.1.9, (26)–(28). The exact axis-dependent coefficient of θ
in the degree-two product is at most .18 on this range. In all three
rows a payment of 3θ suffices.
-/

public section

namespace HarmonicMap

private theorem short_payment {X d θ H h c p Q : ℝ} (hX : X ≤ 2.6) (ht : 0 ≤ θ)
    (hh : 0 < h) (hp : 0 ≤ p) (hw : p * 0.18 ≤ 3 * h) (hq : c - 10 * H + 3 * θ ≤ Q) :
    p / h * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ) - Q ≤
      max (10 * H - c + p * (0.098 * d + 0.036) / h) 0 := by
  have hc : p / h * (0.146 + 0.056 * (X - 2)) ≤ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hX]) hp) hw
  apply le_trans _ (le_max_left _ _)
  rw [mul_add, ← mul_assoc, div_mul_eq_mul_div]
  linarith only [hq, mul_le_mul_of_nonneg_right hc ht]

/-- **(28)** with the full payment in rows I and II, and fraction .70
for the third comparison. -/
theorem self_short_payments (β γ : ℝ) {H X d θ : ℝ} (hX : X ≤ 2.6) (hd' : d ≤ 0.75)
    (hθ : 0 ≤ θ) :
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * X / 3)
      - 4 / 11 * (1 - θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α * Dm)) * θ
    let P := 0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ
    (β = 0.30 → γ = 0.02 → 0.3818 ≤ H →
      let h₄ := 12 * H + 2.73 - 0.472 * d
      let h₆ := 42 * H + 6.09 - 0.472 * d - 1
      0 < h₄ ∧ 0 < h₆ ∧ h₄ + 24 / h₆ ≤ 12 * H + 3.91 - 0.472 * d ∧
        101.5 / h₄ * P - QC 1 ≤ max (10 * H - 5.588 + 101.5 * (0.098 * d + 0.036) / h₄) 0) ∧
    (β = 0.42 → γ = 0.08 → 0.53452 ≤ H →
      let h₄ := 12 * H + 5 - 0.56 * d
      let h₆ := 42 * H + 10.68 - 0.56 * d - 1
      0 < h₄ ∧ 0 < h₆ ∧ h₄ + 40 / h₆ ≤ 12 * H + 6.33 - 0.56 * d ∧
        166 / h₄ * P - QC 1 ≤ max (10 * H - 7.81 + 166 * (0.098 * d + 0.036) / h₄) 0) ∧
    (β = 0.47 → γ = 0.08 → X ≤ 2.32 → 0.5981 ≤ H →
      let h₄ := 12 * H + 5.6 - 0.590 * d
      let h₆ := 42 * H + 11.1 - 0.590 * d - 1
      0 < h₄ ∧ 0 < h₆ ∧ h₄ + 39 / h₆ ≤ 12 * H + 6.91 - 0.590 * d ∧
        193 / h₄ * P - QC 0.70 ≤ max (10 * H - 8.62 + 193 * (0.098 * d + 0.036) / h₄) 0) := by
  intro a h₀ T G L J Dm QC P
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl rfl hH h₄ h₆
    have h4 : 0 < h₄ := by unfold h₄; linarith only [hd', hH]
    have h6 : 0 < h₆ := by unfold h₆; linarith only [hd', hH]
    refine ⟨h4, h6, ?_, ?_⟩
    · have h : 24 / h₆ ≤ 1.18 := by
        rw [div_le_iff₀ h6]
        unfold h₆
        linarith only [hd', hH]
      unfold h₄
      linarith only [h]
    · refine short_payment hX hθ h4 (by norm_num) ?_ ?_
      · unfold h₄
        linarith only [hd', hH]
      · dsimp only [QC, Dm, G, T, J, L, h₀, a]
        linarith only [hX, hθ]
  · rintro rfl rfl hH h₄ h₆
    have h4 : 0 < h₄ := by unfold h₄; linarith only [hd', hH]
    have h6 : 0 < h₆ := by unfold h₆; linarith only [hd', hH]
    refine ⟨h4, h6, ?_, ?_⟩
    · have h : 40 / h₆ ≤ 1.33 := by
        rw [div_le_iff₀ h6]
        unfold h₆
        linarith only [hd', hH]
      unfold h₄
      linarith only [h]
    · refine short_payment hX hθ h4 (by norm_num) ?_ ?_
      · unfold h₄
        linarith only [hd', hH]
      · dsimp only [QC, Dm, G, T, J, L, h₀, a]
        linarith only [hX, hθ]
  · rintro rfl rfl hX' hH h₄ h₆
    have h4 : 0 < h₄ := by unfold h₄; linarith only [hd', hH]
    have h6 : 0 < h₆ := by unfold h₆; linarith only [hd', hH]
    refine ⟨h4, h6, ?_, ?_⟩
    · have h : 39 / h₆ ≤ 1.31 := by
        rw [div_le_iff₀ h6]
        unfold h₆
        linarith only [hd', hH]
      unfold h₄
      linarith only [h]
    · refine short_payment hX hθ h4 (by norm_num) ?_ ?_
      · unfold h₄
        linarith only [hd', hH]
      · dsimp only [QC, Dm, G, T, J, L, h₀, a]
        linarith only [hX', hθ]

end HarmonicMap
