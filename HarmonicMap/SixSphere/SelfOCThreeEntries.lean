module

public import HarmonicMap.Defs.SelfBlock
import HarmonicMap.SixSphere.SelfTransverseAxis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The degree-one to degree-two transverse entries

III.5E.1 of `main.tex`. In the input of (TM) the tangential coordinate
occurs only at order one, and the lowering coordinate only at order zero.
The six squares below follow the column order of the bilinear form.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem oc_three_factors (p : ℕ) (hp : p ≤ 2) :
    let n := (p : ℝ) * (p + 3 : ℝ)
    (selfModeU 1 * selfTransverseA 2 p) ^ 2 = (18 - n) / 96 ∧
    (-(selfModeU 1 * selfTransverseN 2 p) / 2) ^ 2 = n / 240 ∧
    (2 * selfModeU 1 * selfTransverseL 2 p / (2 * 3)) ^ 2 = (10 - n) / 1440 ∧
    (selfChainWeight 1 p * Real.sqrt (3 * 4 / (2 * 5))) ^ 2 = (10 - n) / 40 ∧
    (selfModeV 2 * selfTransverseN 1 p / 5) ^ 2 = n / 240 ∧
    (selfModeV 2 * selfTransverseL 1 0) ^ 2 = 5 / 36 := by
  intro n
  have hw (i : ℕ) (hi : p ≤ i + 1) :
      selfChainWeight i p ^ 2 =
        (((i : ℝ) + 1 - p) * (i + 4 + p)) / ((2 * i + 4) * (2 * i + 6)) := by
    have hn : 0 ≤ (i : ℝ) + 1 - p := sub_nonneg.mpr (by exact_mod_cast hi)
    exact Real.sq_sqrt (by positivity)
  have hu (i : ℕ) : selfModeU i ^ 2 = ((i : ℝ) + 1) / (2 * i + 6) :=
    Real.sq_sqrt (by positivity)
  have hv (i : ℕ) : selfModeV i ^ 2 = ((i : ℝ) + 3) / (2 * i + 2) :=
    Real.sq_sqrt (by positivity)
  have hn (i : ℕ) : selfTransverseN i p ^ 2 = n / (((i : ℝ) + 1) * (i + 3)) := by
    unfold n
    exact Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold selfTransverseA n
    rw [mul_pow, div_pow, hu, hu, hw 2 (hp.trans (by decide))]
    push_cast
    ring
  · rw [div_pow, neg_sq, mul_pow, hu, hn]
    push_cast
    ring
  · unfold n
    rw [self_transverse_lower_weight 1 p, div_pow, mul_pow, mul_pow, div_pow, hu, hv, hw 1 hp]
    push_cast
    ring
  · unfold n
    rw [mul_pow, hw 1 hp, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  · rw [div_pow, mul_pow, hv, hn]
    push_cast
    ring
  · rw [self_transverse_lower_weight 0 0, mul_pow, div_pow, hv, hv, selfChainWeight,
      Real.sq_sqrt (by norm_num)]
    norm_num

/-- The six signed entries of (TM) and their squares for the comparison in (OC3). -/
theorem self_oc_three_entries {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℕ) (hp : p ≤ 2) (u m h : ℝ) (x y : Fin 3 → E)
    (hx : p ≠ 1 → x 1 = 0) (hl : p ≠ 0 → x 2 = 0) :
    let n := (p : ℝ) * (p + 3 : ℝ)
    let a := selfModeU 1 * selfTransverseA 2 p * (u - m + (m - h))
    let b := -(selfModeU 1 * selfTransverseN 2 p) / 2 * (u - m - 2 * (m - h))
    let d := 2 * selfModeU 1 * selfTransverseL 2 p / (2 * 3) *
      (u - m + 2 * 3 / 2 * (m - h) + 4 * 5 / 2 * (m + h))
    let c := if p = 1 then selfChainWeight 1 p * Real.sqrt (3 * 4 / (2 * 5)) * (u - m) else 0
    let e := if p = 1 then selfModeV 2 * selfTransverseN 1 p / 5 * (u - m + 5 * (m + h)) else 0
    let f := if p = 0 then selfModeV 2 * selfTransverseL 1 p * (u - m + (m + h)) else 0
    selfBlockForm 1 p (u - m) (m - h) (m + h) x y =
      a * ⟪x 0, y 0⟫ + b * ⟪x 0, y 1⟫ + d * ⟪x 0, y 2⟫ +
        c * ⟪x 1, y 1⟫ + e * ⟪x 1, y 2⟫ + f * ⟪x 2, y 2⟫ ∧
    a ^ 2 = (18 - n) / 96 * (u - h) ^ 2 ∧
    b ^ 2 = n / 240 * (u - 3 * m + 2 * h) ^ 2 ∧
    d ^ 2 = (10 - n) / 1440 * (u + 12 * m + 7 * h) ^ 2 ∧
    c ^ 2 = (if p = 1 then (10 - n) / 40 * (u - m) ^ 2 else 0) ∧
    e ^ 2 = (if p = 1 then 1 / 60 * (u + 4 * m + 5 * h) ^ 2 else 0) ∧
    f ^ 2 = (if p = 0 then 5 / 36 * (u + h) ^ 2 else 0) := by
  intro n a b d c e f
  obtain ⟨ha, hb, hd, hc, he, hf⟩ := oc_three_factors p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h₀ : p = 0
    · norm_num [selfBlockForm, a, b, d, c, e, f, h₀, hx (by omega)]
    by_cases h₁ : p = 1
    · norm_num [selfBlockForm, a, b, d, c, e, f, h₁, hl h₀]
    · norm_num [selfBlockForm, a, b, d, c, e, f, h₀, h₁, hx h₁, hl h₀]
  · unfold a n
    rw [mul_pow, ha]
    ring
  · unfold b n
    rw [mul_pow, hb]
    ring
  · unfold d n
    rw [mul_pow, hd]
    ring
  · unfold c n
    split
    · rw [mul_pow, hc]
    · norm_num
  · unfold e
    split
    · rename_i h₁
      rw [mul_pow, he, h₁]
      push_cast
      ring
    · norm_num
  · unfold f
    split
    · rename_i h₀
      rw [h₀, mul_pow, hf]
      ring
    · norm_num

end HarmonicMap
