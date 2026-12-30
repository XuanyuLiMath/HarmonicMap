module

public import HarmonicMap.Defs.SelfOB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The directional costs

III.8.4 of `main.tex`: the first three lines of (8.9), for the terms with `V₀`, `F_±` and `μ_*`. The
last line is in `SelfFinalBranch`. The multiplier `k` is `λ_R`, `w` is the inverse
weight, and `ρ = g / (24 t)`.
-/

public section

namespace HarmonicMap

/-- The ratio of the two scales is at most the affine bound `1 - .242 p`. -/
theorem self_final_ratio {p g t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (ht : 0 < t)
    (h : (1 + 0.28 * p + 0.04 * p ^ 2) * g ≤ t) :
    0 ≤ g / (24 * t) ∧ g / (24 * t) ≤ (1 - 0.242 * p) / 24 := by
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_⟩
  have hc : 0 ≤ 1 - 0.242 * p := by linarith only [hp']
  have hq : 1 ≤ (1 - 0.242 * p) * (1 + 0.28 * p + 0.04 * p ^ 2) := by
    have h₂ : p ^ 2 ≤ p := by nlinarith only [hp, hp']
    have h₃ : p ^ 3 ≤ p := by nlinarith only [hp, hp', h₂]
    nlinarith only [hp, h₂, h₃]
  nlinarith only [mul_le_mul_of_nonneg_left h hc, mul_le_mul_of_nonneg_right hq hg]

/-- The first line of (8.9), with `.16 / .70` rounded to `.228`. -/
theorem self_final_mu {p g L u k t w q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g)
    (hL : L ≤ 1) (hu : u ≤ 1.007 + 0.085 * L - 0.1524 * p ^ 2 + 0.30875 * p ^ 2 * g)
    (hk : 0.394 ≤ k) (hk' : k ≤ 0.71) (ht : 0.05 + g ≤ t) (hw' : w ≤ 0.025)
    (hq : q ≤ g) (hq' : q ≤ 0.70) :
    25.5 * w * max ((0.2062 + 0.0594 * k) * u - 1.114 * k * t) 0 ≤ 0.16 - 0.228 * q := by
  have hy : p ^ 2 ≤ 1 := by nlinarith only [hp, hp']
  have hu' : u ≤ 1.092 + 0.30875 * g := by
    nlinarith only [hu, hL, sq_nonneg p, mul_le_mul_of_nonneg_right hy hg]
  have hr : 0 ≤ 0.16 - 0.228 * q := by linarith only [hq']
  have hm : (0.2062 + 0.0594 * k) * u - 1.114 * k * t ≤ (0.16 - 0.228 * q) / (25.5 * 0.025) := by
    have h₁ : (0.2062 + 0.0594 * k) * u ≤ (0.2062 + 0.0594 * k) * (1.092 + 0.30875 * g) :=
      mul_le_mul_of_nonneg_left hu' (by linarith only [hk])
    have h₂ : 1.114 * k * (0.05 + g) ≤ 1.114 * k * t :=
      mul_le_mul_of_nonneg_left ht (by linarith only [hk])
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [h₁, h₂, hq, hk', mul_nonneg (sub_nonneg.mpr hk) hg, hg]
  have hM : max ((0.2062 + 0.0594 * k) * u - 1.114 * k * t) 0 ≤
      (0.16 - 0.228 * q) / (25.5 * 0.025) := max_le hm (div_nonneg hr (by norm_num))
  have h₀ := le_max_right ((0.2062 + 0.0594 * k) * u - 1.114 * k * t) 0
  calc 25.5 * w * max ((0.2062 + 0.0594 * k) * u - 1.114 * k * t) 0
      ≤ 25.5 * 0.025 * max ((0.2062 + 0.0594 * k) * u - 1.114 * k * t) 0 :=
        mul_le_mul_of_nonneg_right (by linarith only [hw']) h₀
    _ ≤ 25.5 * 0.025 * ((0.16 - 0.228 * q) / (25.5 * 0.025)) :=
        mul_le_mul_of_nonneg_left hM (by norm_num)
    _ = 0.16 - 0.228 * q := by field_simp

/-- The second line of (8.9). -/
theorem self_final_v {p ρ w : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ (1 - 0.242 * p) / 24) (hw' : w ≤ 0.025) :
    w * selfOBV p ρ ≤ 6.63 + 0.74 * p := by
  have h₀ : 0 ≤ selfOBV p ρ := by unfold selfOBV selfOBUpper; positivity
  refine (mul_le_mul_of_nonneg_right hw' h₀).trans ?_
  unfold selfOBV selfOBUpper
  nlinarith only [hp, hp', hρ', mul_le_mul_of_nonneg_left hp' hp]

/-- The two endpoints for the first pure coefficient, with `k` in its interval. -/
theorem self_final_ab {p k : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 0.394 ≤ k) (hk' : k ≤ 0.704) :
    0 ≤ selfOBA p k ∧ selfOBA p k ≤ 11.68 + 2.90 * p ∧ 0 ≤ selfOBB p k ∧
      selfOBB p k ≤ 4.26 + 3.55 * p := by
  have h₁ := mul_nonneg hp (sub_nonneg.mpr hk)
  have h₂ := mul_nonneg hp (sub_nonneg.mpr hk')
  have h₃ := mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr hk)
  refine ⟨?_, ?_, le_max_right _ _, max_le ?_ (by linarith only [hp])⟩
  · unfold selfOBA; nlinarith only [hk', h₁, hp]
  · unfold selfOBA; nlinarith only [hk, h₃, hp]
  · nlinarith only [hk', h₂, hp]

/-- The products of the scale with the two endpoints. -/
theorem self_final_scaled {p k ρ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 0.394 ≤ k)
    (hk' : k ≤ 0.704) (hρ' : ρ ≤ (1 - 0.242 * p) / 24) :
    ρ * selfOBA p k ≤ 0.487 ∧ ρ * selfOBB p k ≤ 0.247 := by
  obtain ⟨hA, hA', hB, hB'⟩ := self_final_ab hp hp' hk hk'
  have hc : 0 ≤ (1 - 0.242 * p) / 24 := by linarith only [hp']
  constructor
  · refine (mul_le_mul hρ' hA' hA hc).trans ?_
    nlinarith only [hp, hp', sq_nonneg (p - 0.05)]
  · refine (mul_le_mul hρ' hB' hB hc).trans ?_
    nlinarith only [hp, hp', mul_nonneg hp (sub_nonneg.mpr hp')]

/-- The upper bound in the third line of (8.9). -/
theorem self_final_plus {p k ρ w : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 0.394 ≤ k)
    (hk' : k ≤ 0.704) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ (1 - 0.242 * p) / 24) (hw' : w ≤ 0.025) :
    2 * (w * selfOBPlus p k ρ) ≤ 0.98 + 5.74 * p := by
  obtain ⟨-, -, hB, -⟩ := self_final_ab hp hp' hk hk'
  obtain ⟨-, hs⟩ := self_final_scaled hp hp' hk hk' hρ'
  have h₀ : 0 ≤ selfOBPlus p k ρ := by
    unfold selfOBPlus selfOBUpper; positivity
  have h := mul_le_mul_of_nonneg_right hw' h₀
  have hb : selfOBPlus p k ρ ≤ 79.2 * (1.22 * p + 0.095 * p ^ 2 + 0.247) +
      7.44 * p * (1.22 * p + 0.095 * p ^ 2 + 2.55 * ((1 - 0.242 * p) / 24)) := by
    unfold selfOBPlus selfOBUpper
    exact add_le_add (by linarith only [hs])
      (mul_le_mul_of_nonneg_left (by linarith only [hρ']) (by positivity))
  have h₂ : p ^ 2 ≤ p := by nlinarith only [hp, hp']
  have h₃ : p ^ 3 ≤ p := by nlinarith only [hp, hp', h₂]
  nlinarith only [h, hb, hp, h₂, h₃]

/-- The lower bound in the third line of (8.9). -/
theorem self_final_minus {p k ρ w : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 0.394 ≤ k)
    (hk' : k ≤ 0.704) (hρ' : ρ ≤ (1 - 0.242 * p) / 24) (hw : 0 ≤ w)
    (hw' : w ≤ 0.025) :
    -(2 * (w * selfOBMinus p k ρ)) ≤ 1.93 - 1.43 * p := by
  obtain ⟨hs, -⟩ := self_final_scaled hp hp' hk hk' hρ'
  have h₂ : p ^ 2 ≤ p := by nlinarith only [hp, hp']
  have h₃ : p ^ 3 ≤ p ^ 2 := by nlinarith only [hp, hp', h₂, sq_nonneg p]
  have hl : 0.412 * p ≤ selfOBLower p := by unfold selfOBLower; nlinarith only [h₂]
  have hx : 0.412 * p - 0.487 ≤ selfOBLower p - ρ * selfOBA p k := by linarith only [hl, hs]
  have hp₁ : 7.44 * p ≤ 7.44 := by linarith only [hp']
  have hb : -(38.6 - 28.6 * p) ≤ selfOBMinus p k ρ := by
    unfold selfOBMinus
    have hr := mul_le_mul_of_nonneg_left hρ' (show (0 : ℝ) ≤ 7.44 * p * 2.55 by positivity)
    have hd := mul_nonneg (show 0 ≤ 21.69 - 7.44 * p by linarith only [hp'])
      (sub_nonneg.mpr hl)
    have hd' := mul_nonneg (show 0 ≤ 79.2 - 7.44 * p by linarith only [hp'])
      (sub_nonneg.mpr hl)
    rcases min_choice (21.69 * (selfOBLower p - ρ * selfOBA p k))
      (79.2 * (selfOBLower p - ρ * selfOBA p k)) with h | h <;> dsimp only <;> rw [h]
    · nlinarith only [hr, hd, hs, hp, hp', h₂]
    · nlinarith only [hr, hd', hs, hp, hp', h₂]
  have hc : 0 ≤ 38.6 - 28.6 * p := by linarith only [hp']
  nlinarith only [mul_le_mul_of_nonneg_left hb hw, mul_le_mul_of_nonneg_right hw' hc]

end HarmonicMap
