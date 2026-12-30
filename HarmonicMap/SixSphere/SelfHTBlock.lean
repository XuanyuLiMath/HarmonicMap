module

public import HarmonicMap.Defs.SelfHTBlock
public import HarmonicMap.SixSphere.SelfHTFactors
public import HarmonicMap.SixSphere.SelfHTFrobenius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The degree-three weighted block form

III.5B.3, (HT4) and (HT5) of `main.tex`. Match the transverse entries of
(TM) with the six squares. The middle column is absent at zero and only
the raising column is present at transverse degree four.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem ht_three_sq (p : ℕ) (hp : p ≤ 4) (u m h : ℝ) :
    let a := selfModeU 3 * selfTransverseA 4 p * (u - m + (m - h))
    let b := -(selfModeU 3 * selfTransverseN 4 p) / 4 * (u - m - 4 * (m - h))
    let d := 2 * selfModeU 3 * selfTransverseL 4 p / (4 * 5) *
      (u - m + 4 * 5 / 2 * (m - h) + 6 * 7 / 2 * (m + h))
    let c := if p = 0 then 0 else
      selfChainWeight 3 p * Real.sqrt (5 * 6 / (4 * 7)) * (u - m)
    let e := if p = 4 then 0 else selfModeV 4 * selfTransverseN 3 p / 7 * (u - m + 7 * (m + h))
    let f := if p = 4 then 0 else selfModeV 4 * selfTransverseL 3 p * (u - m + (m + h))
    a ^ 2 + b ^ 2 + d ^ 2 + c ^ 2 + e ^ 2 + 1.6 * f ^ 2 = selfHTBlock p u m h := by
  obtain ⟨ha, hb, hd, hc, he, hf⟩ := self_ht_factors p hp
  intro a b d c e f
  dsimp only [a, b, d, c, e, f, selfHTBlock]
  rw [mul_pow, ha, mul_pow (-(selfModeU 3 * selfTransverseN 4 p) / 4), hb,
    mul_pow (2 * selfModeU 3 * selfTransverseL 4 p / (4 * 5)), hd]
  by_cases h₄ : p = 4
  · rw [ite_eq_left h₄, ite_eq_left h₄, ite_eq_right (by omega : ¬ p = 0),
      mul_pow (selfChainWeight 3 p * _), hc, ite_eq_right (by omega : ¬ p ≤ 3),
      ite_eq_left h₄, h₄]
    push_cast
    ring
  have hp₃ : p ≤ 3 := by omega
  rw [ite_eq_left hp₃, ite_eq_right h₄, ite_eq_right h₄,
    mul_pow (selfModeV 4 * selfTransverseN 3 p / 7), he,
    mul_pow (selfModeV 4 * selfTransverseL 3 p), ← mul_assoc (1.6 : ℝ), hf hp₃]
  by_cases h₀ : p = 0
  · rw [ite_eq_left h₀, ite_eq_left h₀]
    ring
  · rw [ite_eq_right h₀, ite_eq_right h₀, mul_pow (selfChainWeight 3 p * _), hc]
    ring

/-- Squared estimate for one transverse block with the full lowering discount. -/
theorem self_ht_block (p : ℕ) (hp : p ≤ 4) (u m h : ℝ) (x y : Fin 3 → E)
    (hx : 3 < p → x 1 = 0) (hx₀ : p = 0 → x 1 = 0) (hl : 3 ≤ p → x 2 = 0) :
    selfBlockForm 3 p (u - m) (m - h) (m + h) x y ^ 2 ≤ selfHTBlock p u m h *
      ((selfBlockMass x - 0.375 * ‖x 2‖ ^ 2) * selfBlockMass y) := by
  let a := selfModeU 3 * selfTransverseA 4 p * (u - m + (m - h))
  let b := -(selfModeU 3 * selfTransverseN 4 p) / 4 * (u - m - 4 * (m - h))
  let d := 2 * selfModeU 3 * selfTransverseL 4 p / (4 * 5) *
    (u - m + 4 * 5 / 2 * (m - h) + 6 * 7 / 2 * (m + h))
  let c := if p = 0 then 0 else
    selfChainWeight 3 p * Real.sqrt (5 * 6 / (4 * 7)) * (u - m)
  let e := if p = 4 then 0 else selfModeV 4 * selfTransverseN 3 p / 7 * (u - m + 7 * (m + h))
  let f := if p = 4 then 0 else selfModeV 4 * selfTransverseL 3 p * (u - m + (m + h))
  have h₁ : selfBlockForm 3 p (u - m) (m - h) (m + h) x y =
      a * ⟪x 0, y 0⟫ + b * ⟪x 0, y 1⟫ + d * ⟪x 0, y 2⟫ +
        c * ⟪x 1, y 1⟫ + e * ⟪x 1, y 2⟫ + f * ⟪x 2, y 2⟫ := by
    by_cases h₄ : p = 4
    · norm_num [selfBlockForm, a, b, d, c, e, f, h₄, hx (by omega), hl (by omega)]
    by_cases h₀ : p = 0
    · norm_num [selfBlockForm, a, b, d, c, e, f, h₀, hx₀ h₀]
    · norm_num [selfBlockForm, a, b, d, c, e, f, h₀, h₄]
  rw [h₁, ← ht_three_sq p hp u m h]
  exact self_ht_frobenius a b d c e f x y

end HarmonicMap
