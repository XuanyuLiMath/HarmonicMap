module

public import HarmonicMap.Defs.SelfNF
public import HarmonicMap.Defs.SelfNR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Mixed coefficients on the diagonal axes

III.7D.3 of `main.tex`. Keep the common multiplier in the lower
bound for the mixed coefficient until both rows have been combined.
-/

open Set

public section

namespace HarmonicMap

/-- The two ordered mixed coefficients and their sum in (FI24). -/
theorem self_ob_mixed {p k e : ℝ} {a c : ℝ × ℝ × ℝ} {f h : ℝ × ℝ × ℝ × ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 0.33 ≤ k) (hk' : k ≤ 0.71)
    (he : |e| ≤ 0.1203 * p)
    (ha : selfNFWithin a (-19.2) (-12.5) 36.9 53.3 13.5 19.5)
    (hc : selfNFWithin c 19.1 23.8 4.2 11.3 0.4 2.5)
    (hf : selfNRWithin f (-17.2) 20.1 46 129 (-50) 2.5 8 101)
    (hh : selfNRWithin h (-17.4) (-1.5) 1 26.6 (-16.5) 1.1 4.9 24.2) :
    let β := a.2.1 + k * c.2.1 + (f.2.1 + k * h.2.1) * e
    let κ := (f.2.2.1 + k * h.2.2.1) * e
    β ∈ Icc 21.69 79.2 ∧ |κ| ≤ 7.44 * p ∧ β + κ ∈ Icc 14 87 := by
  intro β κ
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have h₁ : 0 ≤ f.2.1 + k * h.2.1 := by
    linarith only [hf.2.1.1, mul_le_mul_of_nonneg_left hh.2.1.1 hk₀, hk]
  have h₂ : f.2.1 + k * h.2.1 ≤ 129 + k * 26.6 :=
    add_le_add hf.2.1.2 (mul_le_mul_of_nonneg_left hh.2.1.2 hk₀)
  have h₃ : |(f.2.1 + k * h.2.1) * e| ≤ (129 + k * 26.6) * 0.1203 := by
    rw [abs_mul, abs_of_nonneg h₁]
    exact mul_le_mul h₂ (by linarith only [he, hp']) (abs_nonneg _) (h₁.trans h₂)
  have hβ : β ∈ Icc 21.69 79.2 := by
    unfold β
    constructor
    · linarith only [ha.2.1.1, mul_le_mul_of_nonneg_left hc.2.1.1 hk₀, (abs_le.mp h₃).1, hk]
    · linarith only [ha.2.1.2, mul_le_mul_of_nonneg_left hc.2.1.2 hk₀, (abs_le.mp h₃).2, hk']
  have h₄ : |f.2.2.1 + k * h.2.2.1| ≤ 61.715 := by
    apply abs_le.mpr
    constructor
    · linarith only [hf.2.2.1.1, mul_le_mul_of_nonneg_left hh.2.2.1.1 hk₀, hk']
    · linarith only [hf.2.2.1.2, mul_le_mul_of_nonneg_left hh.2.2.1.2 hk₀, hk']
  have hκ : |κ| ≤ 7.44 * p := by
    unfold κ
    rw [abs_mul]
    linarith only [mul_le_mul h₄ he (abs_nonneg _) (by norm_num), hp]
  refine ⟨hβ, hκ, ?_, ?_⟩
  · linarith only [hβ.1, (abs_le.mp hκ).1, hp']
  · linarith only [hβ.2, (abs_le.mp hκ).2, hp']

end HarmonicMap
