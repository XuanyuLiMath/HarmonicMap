module

public import HarmonicMap.SixSphere.SelfLQChord
public import HarmonicMap.SixSphere.SelfLQRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse parameters of the tangential column

III.7B.1 of `main.tex`. Test the lower affine bound on the
second diagonal against the two endpoint numerators in (FI2).
This leaves the stated reserve for the fixed source.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The parameters of (FI2) satisfy (EV6) on the tangential column. -/
theorem self_lq_tangential
    {p g δ c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 8.6)
    (hd : 0 ≤ δ) (hd' : δ ≤ 0.30) (hc : c ≤ 3) :
    selfLQBlock (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
      (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c)
      (selfLQZ p g δ c) (selfLQAZ p g δ c) 8 := by
  let L := selfLQZ p g δ c
  let U := -9.08 + 0.949 * p + 4.083 * δ
  let Z := selfLPE 90 17.99 p g δ c
  have h₀ : U ^ 2 ≤ 6 * 40.15 := by
    refine le_trans (b := (9.08 : ℝ) ^ 2) (sq_le_sq' ?_ ?_) (by norm_num)
    · unfold U; linarith only [hp, hd]
    · unfold U; linarith only [hp', hd']
  have h₁ : (U + 2.255 * 8.6) ^ 2 ≤
      (6 + 0 * 8.6) * (40.15 + (-0.01) * 8.6) := by
    refine le_trans (b := (12.487 : ℝ) ^ 2) (sq_le_sq' ?_ ?_) (by norm_num)
    · unfold U; linarith only [hp, hd]
    · unfold U; linarith only [hp', hd']
  have hl : 40.15 + (-0.01) * g ≤ Z - L := by
    dsimp only [Z, L, selfLPE, selfLQZ, selfLQY]
    linarith only [hp', hd]
  have hZ : 0 < Z - L := by linarith only [hl, hg, hg']
  have hq := self_lq_chord (a := 6) (b := 0) (u := U) (v := 2.255)
    hg hg' (by positivity) hZ hl (by norm_num) h₀ h₁
  have heq : selfLPP (-9.08) 2.255 p g δ = U + 2.255 * g := by
    unfold selfLPP U
    ring
  obtain ⟨-, -, hd₀, he, -, -, ht⟩ := self_lq_range hp hp' hg hd hc
  refine ⟨hd₀, he, by norm_num, ht, sub_pos.mp hZ, ?_⟩
  rw [heq]
  change selfLQAZ p g δ c ≤ selfLPA 58 7.06 p g δ c - (U + 2.255 * g) ^ 2 / (Z - L)
  dsimp only [selfLQAZ, selfLPA]
  linarith only [hq, hg]

end HarmonicMap
