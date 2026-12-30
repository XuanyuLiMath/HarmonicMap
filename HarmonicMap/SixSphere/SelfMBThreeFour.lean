module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The joint estimates for the total low moments

III.1.25, `main.tex` lines 10105–10142. Specialize (MB2) twice
and combine the second specialization with the last inequality of
(G17). The sum of the two directional costs uses full squared norms.
-/

public section

namespace HarmonicMap

private theorem mb_three_coeff {l ℓ : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10) (he : l ≤ ℓ) :
    0.15 * (1.049 + 1.30 * l) ≤
      3 / 16 * (1.305 - 0.014652 / 0.21 - 1.381 / (3.50 - 8.5 * l) + 2.41 * ℓ) := by
  have hp : 0 < 3.50 - 8.5 * l := by linarith only [hl']
  have h : 1.381 / (3.50 - 8.5 * l) ≤
      1.305 - 0.014652 / 0.21 + 2.41 * l - 16 / 3 * (0.15 * (1.049 + 1.30 * l)) := by
    rw [div_le_iff₀ hp]
    linarith only [hl, mul_nonneg hl (sub_nonneg.mpr hl')]
  linarith only [he, h]

/-- The total moment bounds (MB3) and (MB4) in the notation of III.1.25. -/
theorem self_mb_three_four {s ℓ M b p : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (h₁₇ : 3.20 * M ^ 2 + (0.103 + 0.451 * ℓ) * b ^ 2 + 0.0298 * p ^ 2 +
      0.0315 * (s * ℓ) < 0.03460 * s)
    (h₂ : ∀ σ c : ℝ, 1.24 ≤ σ → 0 < c → c ≤ 0.3868 →
      0 ≤ 1.305 - 0.014652 / c - 1.381 / σ + 2.41 * ℓ →
      (10.32 - σ) * M ^ 2 + (0.3868 - c) / 17 * p ^ 2 + 0.063 * (s * ℓ) +
        3 / 16 * (1.305 - 0.014652 / c - 1.381 / σ + 2.41 * ℓ) * b ^ 2 < 0.03856 * s) :
    let l := s * ℓ
    let R := (0.15 * b ^ 2 + 6.5 * M ^ 2) / 0.03857
    (1.049 + 1.30 * l) * R + 1.63 * l + 0.269 * p ^ 2 < 1 ∧
      R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l := by
  intro l R
  have hle : l ≤ ℓ := mul_le_of_le_one_left hl hs'
  have hl₀ : 0 ≤ l := mul_nonneg hs.le hl
  have hl₁ := hle.trans hl'
  have hcost := mb_three_coeff hl₀ hl₁ hle
  have hm := sq_nonneg M
  have hb := sq_nonneg b
  have hp := sq_nonneg p
  constructor
  · have hthree := h₂ (3.50 - 8.5 * l) 0.21 (by linarith only [hl₁]) (by norm_num)
      (by norm_num) (by linarith only [hcost, hl₀])
    change (10.32 - (3.50 - 8.5 * l)) * M ^ 2 + (0.3868 - 0.21) / 17 * p ^ 2 +
      0.063 * l + _ < _ at hthree
    unfold R
    rw [← lt_sub_iff_add_lt, ← lt_sub_iff_add_lt, ← mul_div_assoc, div_lt_iff₀ (by norm_num)]
    linarith only [hthree, mul_le_mul_of_nonneg_right hcost hb, hm, hp, hl₀,
      mul_nonneg hl₀ hm, hs']
  rw [le_sub_iff_add_le]
  apply le_min
  · have hfour := h₂ 3.82 0.105 (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hl])
    unfold R l
    rw [← le_sub_iff_add_le, div_le_iff₀ (by norm_num)]
    norm_num at hfour
    linarith only [hfour, hp, hb, mul_nonneg hl hb, mul_nonneg hs.le hl, hs']
  · unfold R l
    rw [← le_sub_iff_add_le, div_le_iff₀ (by norm_num)]
    linarith only [h₁₇, hp, hb, mul_nonneg hl hb, mul_nonneg hs.le hl, hs']

end HarmonicMap
