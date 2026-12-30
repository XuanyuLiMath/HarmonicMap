module

public import HarmonicMap.Defs.SelfOCNorm
public import HarmonicMap.SixSphere.SelfOCFactors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The degree-two entries after weighting

III.5D.2 and III.5G.2 of `main.tex`. The column bound and the Frobenius sum are
expressed in the same six signed entries. At order three only the first
two entries need to be tested against the raising input.
-/

public section

namespace HarmonicMap

/-- Substitution of (5D.1) and (5D.2) in the two matrix comparisons. -/
theorem self_oc_entries (even first : Bool) (p : ℕ) (hp : p ≤ 3) (u m h : ℝ) :
    let a := selfModeU 2 * selfTransverseA 3 p * (u - m + (m - h))
    let b := -(selfModeU 2 * selfTransverseN 3 p) / 3 * (u - m - 3 * (m - h))
    let d := 2 * selfModeU 2 * selfTransverseL 3 p / (3 * 4) *
      (u - m + 3 * 4 / 2 * (m - h) + 5 * 6 / 2 * (m + h))
    let c := if p = 0 then 0 else
      selfChainWeight 2 p * Real.sqrt (4 * 5 / (3 * 6)) * (u - m)
    let e := if p = 3 then 0 else selfModeV 3 * selfTransverseN 2 p / 6 * (u - m + 6 * (m + h))
    let f := if p = 3 then 0 else selfModeV 3 * selfTransverseL 2 p * (u - m + (m + h))
    (p = 0 → b = 0 ∧ c = 0 ∧ e = 0) ∧
      selfOCNorm even first p a b d c e f = selfOCBlock even first p u m h := by
  intro a b d c e f
  let n := (p : ℝ) * (p + 3 : ℝ)
  obtain ⟨ha, hb, hd, hc, he, hf⟩ := self_oc_factors p hp
  have h₁ : a ^ 2 = (0.21 - 0.0075 * n) * (u - h) ^ 2 := by
    unfold a n
    rw [mul_pow, ha]
    ring
  have h₂ : b ^ 2 = n / 720 * (u - 4 * m + 3 * h) ^ 2 := by
    unfold b n
    rw [mul_pow, hb]
    ring
  have h₃ : c ^ 2 = if p = 0 then 0 else (18 - n) / 72 * (u - m) ^ 2 := by
    unfold c n
    split
    · norm_num
    · rw [mul_pow, hc]
  have h₄ : d ^ 2 = (18 - n) / 7200 * (u + 20 * m + 9 * h) ^ 2 := by
    unfold d n
    rw [mul_pow, hd]
    ring
  have h₅ : e ^ 2 = if p = 3 then 0 else n / 720 * (u + 5 * m + 6 * h) ^ 2 := by
    unfold e n
    split
    · norm_num
    · rw [mul_pow, he]
      ring
  constructor
  · intro h₀
    norm_num [n, h₀] at h₂ h₃ h₅
    exact ⟨h₂, h₃, h₅⟩
  by_cases h₀ : p = 3
  · have hz : f = 0 := ite_eq_left h₀
    simp only [selfOCNorm, h₁, h₂, h₃, h₄, h₅, hz]
    norm_num [selfOCBlock, n, h₀]
  have h₆ : f ^ 2 = (0.1875 - 0.01875 * n) * (u + h) ^ 2 := by
    unfold f n
    rw [ite_eq_right h₀, mul_pow, hf (by omega)]
    ring
  have ht : ¬3 < p := not_lt.mpr hp
  simp only [selfOCNorm, selfOCBlock, h₁, h₂, h₃, h₄, h₅, h₆, h₀, ht, ite_false, n]
  cases even <;> simp

end HarmonicMap
