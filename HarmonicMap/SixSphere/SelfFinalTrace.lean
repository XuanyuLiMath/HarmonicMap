module

public import HarmonicMap.SixSphere.SelfFinalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound for all inverse costs

III.8.3 of `main.tex`: the two trace coordinates of (FI21) are bounded by the column `b'`, and this
gives (8.6).
-/

public section

namespace HarmonicMap

/-- The spread pays the term `.116 p² a` in the column. -/
private theorem self_final_spread {p m a t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (hm : (0.28064 - 0.0365 * p) * p ≤ m) (ht : (1 + 0.28 * p + 0.04 * p ^ 2) * a ≤ t) :
    0.116 * p ^ 2 * a ≤ 1.59 * m ^ 2 * t := by
  have hn : 0 ≤ (0.28064 - 0.0365 * p) * p := mul_nonneg (by linarith only [hp']) hp
  have hc : 0 ≤ (1 + 0.28 * p + 0.04 * p ^ 2) * a := by positivity
  have h₁ := mul_le_mul (pow_le_pow_left₀ hn hm 2) ht hc (sq_nonneg m)
  have h₂ : 0.116 ≤ 1.59 * ((0.28064 - 0.0365 * p) ^ 2 * (1 + 0.28 * p + 0.04 * p ^ 2)) := by
    have h₃ := mul_nonneg hp (sub_nonneg.mpr hp')
    nlinarith only [hp, hp', h₃, mul_nonneg h₃ hp, mul_nonneg (mul_nonneg h₃ hp) hp]
  have h₄ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg p) ha)
  linarith only [h₁, h₄]

/-- Both signs of the third trace coordinate after the elimination. -/
private theorem self_final_low {p g r X V Y Z t u J B k a T : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hX : 0 ≤ X) (hV : 0 ≤ V) (hY : |Y| ≤ X * V) (hg : g = 20 * X ^ 2 + 280 * V ^ 2)
    (hk : k = selfNYK 0.87 Z t) (hk₀ : 0.33 ≤ k) (hk₁ : k ≤ 0.71) (hga : g ≤ a) (haT : a ≤ T)
    (htT : t ≤ T) (hu : u ≤ 1.3805) (hr : 0.116 * p ^ 2 * a ≤ 1.59 * r * t)
    (h : selfOFTrace p g r X V Y Z t u J B) :
    |J| ≤ selfPBZero p a T X V Y + k * selfPBOne p T X V Y := by
  obtain ⟨-, -, hJ, hJ'⟩ := h
  rw [← hk] at hJ'
  have hp₂ : p ^ 2 ≤ 1 := by nlinarith only [hp, hp']
  have hg₀ : 0 ≤ g := by rw [hg]; positivity
  have hW := mul_nonneg hX hV
  have hk' : 0 ≤ k := by linarith only [hk₀]
  obtain ⟨hY₁, hY₂⟩ := abs_le.mp hY
  have hT₀ : 0 ≤ T := hg₀.trans (hga.trans haT)
  unfold selfPBZero selfPBOne
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left hY₂ (show 0 ≤ 62.5 + 12.5 * k by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hk₁ (sq_nonneg X)
    have h₃ := mul_le_mul_of_nonneg_right hk₁ hW
    have h₄ := mul_le_mul_of_nonneg_right hk₀ hT₀
    have h₅ : 0.116 * p ^ 2 * a ≤ 0.116 * T := by
      have := mul_le_mul hp₂ haT (hg₀.trans hga) (by norm_num)
      linarith only [this]
    have h₆ : 0 ≤ 31.1 * X ^ 2 - 65 * (X * V) + 49.8 * V ^ 2 := by
      nlinarith only [sq_nonneg (X - 1.045 * V), sq_nonneg V, sq_nonneg X]
    have h₇ : 0 ≤ (5.5 * p + 1.1 * (k * p)) * X ^ 2 + (15.2 * p + 3.3 * (k * p)) * (X * V) +
        5 * (k * V ^ 2) := by positivity
    linarith only [hJ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hg, hga.trans haT, hW, sq_nonneg X,
      sq_nonneg V]
  · have h₁ := mul_le_mul_of_nonneg_left htT hk'
    have h₂ : 0 ≤ k * V ^ 2 := by positivity
    rw [hg] at hJ'
    refine hJ'.trans ?_
    linarith only [h₁, h₂, htT, hu, hr, mul_nonneg hk' hT₀]

/-- (8.6): all inverse costs in (FS1) are at most the bound in the final comparison. -/
theorem self_final_cost {p g R L τ m X V Y t u J B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hX : 0 ≤ X) (hV : 0 ≤ V) (hY : |Y| ≤ X * V) (hg : g = 20 * X ^ 2 + 280 * V ^ 2)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hZ : 0 < selfPZ p g R L) (hZ' : selfPZ p g R L ≤ 28)
    (hm : (0.28064 - 0.0365 * p) * p ≤ m) (ht : selfPS p g R L ≤ t)
    (ht' : t ≤ τ * selfPA p g R L) (ht₂ : t ≤ 2.71) (hu : u ≤ 1.3805)
    (h : selfOFTrace p g (m ^ 2) X V Y (selfPZ p g R L) t u J B) :
    selfOFT p g (selfPZ p g R L) t J B ≤ selfPCost p g R L τ X V Y := by
  have hg₀ : 0 ≤ g := by rw [hg]; positivity
  have hga : g + 0.05 ≤ selfPA p g R L := by
    unfold selfPA; linarith only [hR, hL, sq_nonneg p]
  have ha : 0 ≤ selfPA p g R L := by linarith only [hga, hg₀]
  have has : selfPA p g R L ≤ selfPS p g R L := by
    unfold selfPS
    exact le_mul_of_one_le_left ha (by linarith only [hp, sq_nonneg p])
  have hs₀ : 0.05 ≤ selfPS p g R L := by linarith only [hga, has, hg₀]
  have hgt : g ≤ t := by linarith only [hga, has, ht]
  have ht₀ : 0.05 ≤ t := hs₀.trans ht
  have ht₁ : 0 < t := by linarith only [ht₀]
  obtain ⟨-, hk, hk'⟩ := self_ny_interval (η := 0.87) le_rfl hZ hZ' ht₀ ht₂
  change 0.33 ≤ selfNYK 0.87 (selfPZ p g R L) t at hk
  change selfNYK 0.87 (selfPZ p g R L) t ≤ 0.71 at hk'
  have hJ := self_final_low hp hp' hX hV hY hg rfl hk hk' (by linarith only [hga])
    (has.trans (ht.trans ht')) ht' hu (self_final_spread hp hp' ha hm ht) h
  have hB : B ≤ selfPBOne p (τ * selfPA p g R L) X V Y := by
    refine h.2.1.trans ?_
    unfold selfPBOne
    linarith only [ht']
  have h₁ := self_final_pair hZ hs₀ ht h.1.1 hB hJ
  have h₂ := self_final_tail hZ hg₀ hgt ht'
  have h₃ := self_final_price hp hg₀ hgt ht₁ ht'
  have h₄ : (0.134 * g) ^ 2 / (4 * (18.5 + 38.72 * t)) ≤
      (0.134 * g) ^ 2 / (4 * (18.5 + 38.72 * g)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hgt])
  unfold selfOFT selfNYTraceCost selfPCost selfPScalar
  dsimp only
  linarith only [h₁, h₂, h₃, h₄, ht]

end HarmonicMap
