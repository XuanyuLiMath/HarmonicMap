module

public import HarmonicMap.Defs.SelfNF
public import HarmonicMap.Defs.SelfNR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two pure coefficients of the symmetric source

III.7D.3 of `main.tex`. Combine the degree-three and degree-five
intervals in (FI15–16) before estimating the two diagonal products.
-/

open Set

public section

namespace HarmonicMap

/-- The axial bounds on α and γ used in (FI9). -/
theorem self_ob_pure {p k e : ℝ} {a c : ℝ × ℝ × ℝ} {f h : ℝ × ℝ × ℝ × ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 0.33 ≤ k) (hk' : k ≤ 0.71)
    (he : |e| ≤ 0.1203 * p)
    (ha : selfNFWithin a (-19.2) (-12.5) 36.9 53.3 13.5 19.5)
    (hc : selfNFWithin c 19.1 23.8 4.2 11.3 0.4 2.5)
    (hf : selfNRWithin f (-17.2) 20.1 46 129 (-50) 2.5 8 101)
    (hh : selfNRWithin h (-17.4) (-1.5) 1 26.6 (-16.5) 1.1 4.9 24.2) :
    let α := a.1 + k * c.1 + (f.1 + k * h.1) * e
    let γ := a.2.2 + k * c.2.2 + (f.2.2.2 + k * h.2.2.2) * e
    let A := 19.2 - 19.1 * k + 0.1203 * p * (17.2 + 17.4 * k)
    let B := max (-12.5 + 23.8 * k + 0.1203 * p * (17.2 + 17.4 * k)) 0
    (-15.66) ≤ -A ∧ α ∈ Icc (-A) B ∧ γ ∈ Icc (-0.45) 35.6 := by
  intro α γ A B
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hb : |f.1 + k * h.1| ≤ 17.2 + 17.4 * k := by
    apply abs_le.mpr
    constructor
    · linarith only [hf.1.1, mul_le_mul_of_nonneg_left hh.1.1 hk₀]
    · linarith only [hf.1.2, mul_le_mul_of_nonneg_left hh.1.2 hk₀, hk]
  have hb' := mul_le_mul he hb (abs_nonneg _) (by positivity)
  rw [← abs_mul, abs_le] at hb'
  have hv : |f.2.2.2 + k * h.2.2.2| ≤ 101 + 24.2 * k := by
    apply abs_le.mpr
    constructor
    · linarith only [hf.2.2.2.1, mul_le_mul_of_nonneg_left hh.2.2.2.1 hk₀, hk₀]
    · linarith only [hf.2.2.2.2, mul_le_mul_of_nonneg_left hh.2.2.2.2 hk₀]
  have he' : |e| ≤ 0.1203 := by linarith only [he, hp']
  have hv' := mul_le_mul he' hv (abs_nonneg _) (by positivity)
  rw [← abs_mul, abs_le] at hv'
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold A
    linarith only [hk, hp', mul_le_mul_of_nonneg_right hp' hk₀]
  · unfold A α
    linarith only [ha.1.1, mul_le_mul_of_nonneg_left hc.1.1 hk₀, hb'.1]
  · unfold α B
    apply le_max_of_le_left
    linarith only [ha.1.2, mul_le_mul_of_nonneg_left hc.1.2 hk₀, hb'.2]
  · unfold γ
    linarith only [ha.2.2.1, mul_le_mul_of_nonneg_left hc.2.2.1 hk₀, hv'.1, hk']
  · unfold γ
    linarith only [ha.2.2.2, mul_le_mul_of_nonneg_left hc.2.2.2 hk₀, hv'.2, hk']

end HarmonicMap
