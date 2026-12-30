module

public import HarmonicMap.SixSphere.SelfMWForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak mean bound

III.7A.2 of `main.tex`. Each of the three endpoint checks applies
on its full interval, including when both weak moments vanish.
-/

public section

namespace HarmonicMap

/-- (FI11) with the weak coordinates of (EV15). -/
theorem self_mw_weak (B μ J g p l ℓ m c₁ c₂ : ℝ)
    (hg : 0 ≤ g) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : 0 ≤ l) (hℓ : 0 ≤ ℓ) (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hR : (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857 + 10 * l ≤ 1.734)
    (h : (g ≤ 0.50 ∧ c₁ = 0.046 ∧ c₂ = 0.090) ∨ (g ≤ 1 ∧ c₁ = 0.048 ∧ c₂ = 0.066) ∨
      (g ≤ 5 / 3 ∧ c₁ = 0.044 ∧ c₂ = 0.052)) :
    let V := μ + 0.2 * B
    let R := (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let δ₁ := 0.08 * (R + 10 * l)
    let a := g + (0.05 + 0.19 * p ^ 2) + δ₁
    let t := a / (1 - m)
    let d := a * (1 + 0.83 * m) - g
    R * (-0.50 * J ^ 2 + c₁ * g + c₂ * d + 0.039 * t * ℓ) ≤
      -0.50 * R * J ^ 2 + 0.005 * B ^ 2 + 15.43 * V ^ 2 +
        (g * (0.5837 * B ^ 2 - 1.855 * B * V + 1.73 * V ^ 2) - 0.0002 * g * |B * V|) +
        d * (0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14) +
        t * ℓ * (2.8125 * B ^ 2 + 6.72 * μ ^ 2) := by
  intro V R δ₁ a t d
  have hr : 0 ≤ R := by dsimp only [R]; positivity
  have he : 0 ≤ δ₁ := by dsimp only [δ₁]; positivity
  have ha₀ : 0 ≤ a := by dsimp only [a]; positivity
  have ha : g ≤ a := by dsimp only [a]; linarith only [he, sq_nonneg p]
  have ha' : a ≤ g + 0.37872 := by
    change R + 10 * l ≤ _ at hR
    dsimp only [a, δ₁]
    linarith only [hR, hp', mul_nonneg hp (sub_nonneg.mpr hp')]
  have hd : 0 ≤ d := by
    dsimp only [d]
    linarith only [ha, mul_nonneg ha₀ hm]
  have hd' : d ≤ 0.478 + 0.202 * g := by
    dsimp only [d]
    linarith only [ha', mul_le_mul_of_nonneg_left hm' ha₀, hg]
  have hf := self_mw_form B V g d c₁ c₂ hg hd hd' h
  dsimp only at hf
  rw [show V - 0.2 * B = μ by dsimp only [V]; ring] at hf
  have ht : 0 ≤ t := div_nonneg ha₀ (by linarith only [hm'])
  have hw : 0.039 * R ≤ 2.8125 * B ^ 2 + 6.72 * μ ^ 2 := by
    dsimp only [R]
    rw [← mul_div_assoc, div_le_iff₀ (by norm_num : (0:ℝ) < 0.03857)]
    linarith only [sq_nonneg B, sq_nonneg μ]
  dsimp only [R] at hw ⊢
  linarith only [hf, mul_le_mul_of_nonneg_left hw (mul_nonneg ht hℓ)]

end HarmonicMap
