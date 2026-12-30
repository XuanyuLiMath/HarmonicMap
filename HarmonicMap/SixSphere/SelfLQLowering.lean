module

public import HarmonicMap.SixSphere.SelfLQChord
public import HarmonicMap.SixSphere.SelfLQRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse parameters of the lowering column

III.7B.1 of `main.tex`. Test the lower affine bound on the
second diagonal against the two endpoint numerators in (FI2).
This leaves the stated reserve for the fixed source.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The parameters of (FI2) satisfy (EV6) on the lowering column. -/
theorem self_lq_lowering
    {p g δ c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 8.6)
    (hd : 0 ≤ δ) (hd' : δ ≤ 0.30) (hc : c ≤ 3) :
    selfLQBlock (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c)
      (selfLQY p g δ c) (selfLQAY p g δ c) 2 := by
  let L := selfLQY p g δ c
  let U := -3.88 + 0.949 * p + 4.083 * δ
  let Z := selfLPE 83 21.6 p g δ c
  have h₀ : U ^ 2 ≤ 0.9 * 19.15 := by
    refine le_trans (b := (3.88 : ℝ) ^ 2) (sq_le_sq' ?_ ?_) (by norm_num)
    · unfold U; linarith only [hp, hd]
    · unfold U; linarith only [hp', hd']
  have h₁ : (U + 2.664 * 8.6) ^ 2 ≤
      (0.9 + 1 * 8.6) * (19.15 + (3.6) * 8.6) := by
    refine le_trans (b := (21.205 : ℝ) ^ 2) (sq_le_sq' ?_ ?_) (by norm_num)
    · unfold U; linarith only [hp, hd]
    · unfold U; linarith only [hp', hd']
  have hl : 19.15 + (3.6) * g ≤ Z - L := by
    dsimp only [Z, L, selfLPE, selfLQY]
    linarith only [hp', hd]
  have hZ : 0 < Z - L := by linarith only [hl, hg, hg']
  have hq := self_lq_chord (a := 0.9) (b := 1) (u := U) (v := 2.664)
    hg hg' (by positivity) hZ hl (by norm_num) h₀ h₁
  have heq : selfLPP (-3.88) 2.664 p g δ = U + 2.664 * g := by
    unfold selfLPP U
    ring
  obtain ⟨ha, hb, -, -, hr, -, -⟩ := self_lq_range hp hp' hg hd hc
  refine ⟨ha, hb, by norm_num, hr, sub_pos.mp hZ, ?_⟩
  rw [heq]
  change selfLQAY p g δ c ≤ selfLPA 38.8 9.9 p g δ c - (U + 2.664 * g) ^ 2 / (Z - L)
  dsimp only [selfLQAY, selfLPA]
  linarith only [hq, hg]

end HarmonicMap
