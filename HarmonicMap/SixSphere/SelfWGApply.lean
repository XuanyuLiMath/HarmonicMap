module

public import HarmonicMap.Defs.SelfWGThirteen
public import HarmonicMap.SixSphere.SelfWGSquares
public import HarmonicMap.SixSphere.SelfWGFirst
public import HarmonicMap.SixSphere.SelfWGFifteen
public import HarmonicMap.SixSphere.SelfWGEven
public import HarmonicMap.SixSphere.SelfWGOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From a verified row to (WH13)

III.4G.2 of `main.tex`. The same two multipliers split both mixed entries.
The first two intervals allow a smaller parameter than σ in the even bound.
-/

public section

namespace HarmonicMap

private theorem wg_odd_mean (s J A : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ A)
    (h : J ^ 2 ≤ A * s) : J ^ 2 / (864 * s) ≤ A / 864 := by
  rcases hs.eq_or_lt with h₀ | h₀
  · rw [← h₀, mul_zero, div_zero]
    positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]

/-- Use the strong, weak and spread budgets once in each of the two comparisons. -/
theorem self_wg_apply {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (A u k a c τ υ L T H G b e d δ z : ℝ)
    (hu : 0 ≤ u) (hus : u ≤ s) (hJ : J ^ 2 ≤ A * u) (hp : k * u ≤ 5.5 * P)
    (hA : 0 ≤ A) (hk : 0 ≤ k) (ha : 0 < a) (ht : 0 < τ) (hv : 0 < υ)
    (htv : 1 ≤ τ * υ) (hL : 0 < L) (hT : 0 < T) (hd : 0 ≤ 3.65 - d) (hz : 2 ≤ z)
    (hlo : a ≤ selfWGRho x) (hc : selfWGRho x ≤ c) (hc' : 0.837 * selfWGRho x + 0.1 * x ≤ c)
    (hE : selfWGHeight false x τ L H) (hO : selfWGHeight true x υ T G)
    (hD : (max 0 (108 * (1 + υ) * c - T - 4.14 - 0.69 * z)) ^ 2 ≤
      4 * z * (108 * (1 + υ) * a + 0.69 * (T + 4.14)))
    (hG : G + A / 864 + z ≤ 40.225 - e)
    (h₁ : selfWDHO x s = b + d * s) (h₂ : selfWDHE x = e)
    (h₃ : δ ≤ selfWHOnePhi (1 - x) - 28.65)
    (h₄ : selfWGSeventeen (22.875 + δ - b - H) (3.65 - d) L k A
      (108 * (1 + τ) * c) (108 * (1 + τ) * a)) :
    selfWGThirteen x r R l p P s j J := by
  obtain ⟨hjP, hjS⟩ := le_min_iff.mp hj'
  have hP := hj.trans hjP
  have hB : R + 1.63 * l ≤ 1 - P := by linarith only [hb, sq_nonneg p]
  refine ⟨τ, υ, ht, hv, htv, ?_, ?_⟩
  · have hw := self_wg_height false x R l r p P τ L H hx hR hl hl' hr hL hb hE
    obtain ⟨hn, hf⟩ := self_wg_first x R l P j s τ c a hx hR hl hl' hB
      hj hjP hs ht.le ha.le hlo hc hc'
    obtain ⟨hN, hm⟩ := self_wg_fifteen P s J A u k (3.65 - d) hP hu hus hk hd hJ hp
    obtain ⟨h₅, h₆⟩ := h₄ u hu
    have hq := self_wg_even _ _ _ _ _ _ _ _ _ _ _ _
      (by positivity) hL.le hu hus hj hjP hp hn hN h₅ h₆
    rw [h₁]
    linarith only [hw, hf, hm, hq, h₃]
  · have hw := self_wg_height true x R l r p P υ T G hx hR hl hl' hr hT hb hO
    obtain ⟨hn, hf⟩ := self_wg_first x R l P j s υ c a hx hR hl hl' hB
      hj hjP hs hv.le ha.le hlo hc hc'
    have hj₀ : 0.69 * j ≤ s := by linarith only [hjS, hs]
    have hq := self_wg_odd _ _ _ _ _ _ _ (by positivity) hT.le hz hj hjP hj₀ hn hD
    have hm := wg_odd_mean s J A hs hA (hJ.trans (mul_le_mul_of_nonneg_left hus hA))
    rw [h₂]
    linarith only [hw, hf, hm, hq, hG]

end HarmonicMap
