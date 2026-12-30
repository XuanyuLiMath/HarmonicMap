module

public import HarmonicMap.Defs.SelfLT
public import HarmonicMap.SixSphere.SelfLQTable
public import HarmonicMap.SixSphere.SelfMXMono
public import HarmonicMap.SixSphere.SelfMXSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Decreasing the parameter for the fixed source

III.7B.3 of `main.tex`. Apply the inverse comparison to the low block and
the fourth coefficient of each column. The reserve on the tail is unchanged.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)

private theorem mx_column {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure ℝ) {A P Z D a b z d p g q δ c L B L' B' r : ℝ}
    (h : selfLQBlock (selfLPA A a p q δ c) (selfLPP P b p q δ)
      (selfLPE Z z p q δ c) (selfLPD D d p q δ c) L B r)
    (h' : selfLQBlock (selfLPA A a p g δ c) (selfLPP P b p g δ)
      (selfLPE Z z p g δ c) (selfLPD D d p g δ c) L' B' r)
    (hq : q ≤ g) (hc : c ≤ 3) (hd : 3 ≤ d)
    (hs : (a = 9.9 ∧ b = 2.664 ∧ z = 21.6) ∨ (a = 7.06 ∧ b = 2.255 ∧ z = 17.99))
    (x : ℝ → E) :
    selfLRFixed ν (selfLPA A a p g δ c) (selfLPP P b p g δ)
      (selfLPE Z z p g δ c) (selfLPD D d p g δ c) r x ≤
    selfLRFixed ν (selfLPA A a p q δ c) (selfLPP P b p q δ)
      (selfLPE Z z p q δ c) (selfLPD D d p q δ c) r x := by
  obtain ⟨hl, hD, -, he, -⟩ := self_lq_block h
  obtain ⟨hl', -, -, he', -⟩ := self_lq_block h'
  have hz := hl.trans h.2.2.2.2.1
  have hz' := hl'.trans h'.2.2.2.2.1
  refine self_mx_mono ν x _ _ _ _ _ _ _ _ _ hz
    (sub_pos.mpr ((div_lt_iff₀ hz).mpr (sub_pos.mp he))) hz'
    (sub_pos.mpr ((div_lt_iff₀ hz').mpr (sub_pos.mp he'))) (hl.trans (sub_pos.mp hD)) ?_
    (self_mx_slope A P Z a b z p g q δ c hq hc hs)
  unfold selfLPD
  linarith only [mul_nonneg (sub_nonneg.mpr (hc.trans hd)) (sub_nonneg.mpr hq)]

/-- Capping the parameter at 0.70 gives an upper bound for the fixed inverse cost. -/
theorem self_mx_fixed (ν : Measure ℝ) {p g m : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hg : 0 ≤ g) (hg' : g < 5 / 3) (hm : m < 0.243) (x : ℝ → 𝓢) :
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    selfLTFixed ν p g δ c x ≤ selfLTFixed ν p (min g 0.70) δ c x := by
  intro δ c
  have hc : c ≤ 3 := max_le (by linarith only [hm]) (by norm_num)
  have hq : min g 0.70 ≤ g := min_le_left _ _
  have hq₀ : 0 ≤ min g 0.70 := le_min hg (by norm_num)
  obtain ⟨hy, ha, hn⟩ := self_lq_table hp hp' hq₀ (hq.trans_lt hg') hm
  obtain ⟨hy', ha', hn'⟩ := self_lq_table hp hp' hg hg' hm
  unfold selfLTFixed
  refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun i _ => ?_)
  · exact mx_column ν hy hy' hq hc (by norm_num) (.inl ⟨rfl, rfl, rfl⟩) (fun t => (x t).1)
  · exact mx_column ν ha ha' hq hc (by norm_num) (.inr ⟨rfl, rfl, rfl⟩) (fun t => (x t).2.1)
  · exact mx_column ν hn hn' hq hc (by norm_num) (.inr ⟨rfl, rfl, rfl⟩) (fun t => (x t).2.2 i)

end HarmonicMap
