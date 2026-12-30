module

public import HarmonicMap.SixSphere.SelfLQChord
public import HarmonicMap.SixSphere.SelfLQRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse parameters of the raising column

III.7B.1 of `main.tex`. Test the lower affine bound on the
second diagonal against the two endpoint numerators in (FI2).
This leaves the stated reserve for the fixed source.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The parameters of (FI2) satisfy (EV6) on the raising column. -/
theorem self_lq_raising
    {p g δ c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 8.6)
    (hd : 0 ≤ δ) (hd' : δ ≤ 0.30) (hc : c ≤ 3) :
    selfLQBlock (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
      (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c)
      (selfLQZ p g δ c) (selfLQAZ p g δ c) 2 := by
  let L := selfLQZ p g δ c
  let U := -6.99 + 0.949 * p + 4.083 * δ
  let Z := selfLPE 78 17.99 p g δ c
  have h₀ : U ^ 2 ≤ 2 * 28.15 := by
    refine le_trans (b := (6.99 : ℝ) ^ 2) (sq_le_sq' ?_ ?_) (by norm_num)
    · unfold U; linarith only [hp, hd]
    · unfold U; linarith only [hp', hd']
  have h₁ : (U + 2.255 * 8.6) ^ 2 ≤
      (2 + 0.70 * 8.6) * (28.15 + (-0.01) * 8.6) := by
    refine le_trans (b := (14.577 : ℝ) ^ 2) (sq_le_sq' ?_ ?_) (by norm_num)
    · unfold U; linarith only [hp, hd]
    · unfold U; linarith only [hp', hd']
  have hl : 28.15 + (-0.01) * g ≤ Z - L := by
    dsimp only [Z, L, selfLPE, selfLQZ, selfLQY]
    linarith only [hp', hd]
  have hZ : 0 < Z - L := by linarith only [hl, hg, hg']
  have hq := self_lq_chord (a := 2) (b := 0.70) (u := U) (v := 2.255)
    hg hg' (by positivity) hZ hl (by norm_num) h₀ h₁
  have heq : selfLPP (-6.99) 2.255 p g δ = U + 2.255 * g := by
    unfold selfLPP U
    ring
  obtain ⟨-, -, hd₀, he, -, hs, -⟩ := self_lq_range hp hp' hg hd hc
  refine ⟨hd₀, he, by norm_num, hs, sub_pos.mp hZ, ?_⟩
  rw [heq]
  change selfLQAZ p g δ c ≤ selfLPA 41.1 7.06 p g δ c - (U + 2.255 * g) ^ 2 / (Z - L)
  dsimp only [selfLQAZ, selfLPA]
  linarith only [hq, hg]

end HarmonicMap
