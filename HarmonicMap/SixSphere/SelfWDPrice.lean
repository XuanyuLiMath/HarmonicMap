module

public import HarmonicMap.SixSphere.SelfWDCubics
public import HarmonicMap.SixSphere.SelfWDGradient
public import HarmonicMap.SixSphere.SelfWDQuadratics
public import HarmonicMap.SixSphere.SelfWDTable
public import HarmonicMap.SixSphere.SelfWDWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The cost of the weak degree-two interactions

III.4E.4 of `main.tex`. The joint dual estimate is used
with both columns of (WJ2) below squared height 0.4. For higher
slices (WH12) supplies the upper bound on the first column.
-/

public section

namespace HarmonicMap

/-- The prices hO and hE from (WH12) satisfy (4E.1) on each closed interval. -/
theorem self_wd_price {r x R l y P j N σ : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (he : r ^ 2 = 1 - x)
    (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hp : 0 ≤ P) (hj : j ^ 2 ≤ 0.1104 * P)
    (hb : R + P + 1.63 * l ≤ min (1 - 0.414 * y) (1.825 - 1.568 * y))
    (hN : 0 ≤ N) (hs : 0 ≤ σ) (hJ : N ≤ min (selfWJA r * σ) (selfWJB r * P)) :
    let Q := 62.5 * j * (Real.sqrt (l * x) + 0.369 * Real.sqrt R)
    let E := selfWDD false r R l y (Q ^ 2 / 8)
    let O := selfWDD true r R l y (Q ^ 2 / 8)
    (0 ≤ x → x ≤ 0.1 → selfWDPair r N σ E O 5 12) ∧
    (0.1 ≤ x → x ≤ 0.4 → selfWDPair r N σ E O 3.65 9) ∧
    (0.4 ≤ x → x ≤ 0.5 → selfWDPair r N σ E O (3.5 + 0.5 * σ) 9) ∧
    (0.5 ≤ x → x ≤ 0.7 → selfWDPair r N σ E O (3 + 1.15 * σ) 8.5) ∧
    (0.7 ≤ x → x ≤ 0.75 → selfWDPair r N σ E O (3.3 + 1.1 * σ) 8.5) ∧
    (0.75 ≤ x → x ≤ 0.8 → selfWDPair r N σ E O (3.85 + σ) 8.5) ∧
    (0.8 ≤ x → x ≤ 1 → selfWDPair r N σ E O (4.75 + σ) 8.5) := by
  intro Q E O
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ :=
    self_wd_table hr hx he hR hl hl' hy hy' hp hj hb
  obtain ⟨hm, -, w₁, w₂, w₃, -, -⟩ := self_wj_two hr.le hx he
  obtain ⟨-, -, a₃, a₄, a₅, a₆, a₇⟩ := self_wd_window hr.le hx he
  obtain ⟨ha, hb'⟩ := le_min_iff.mp hJ
  have ha' {a : ℝ} (h : selfWJA r ≤ a) := ha.trans (mul_le_mul_of_nonneg_right h hs)
  have hB {b : ℝ} (h : selfWJB r ≤ b) := hb'.trans (mul_le_mul_of_nonneg_right h hp)
  have hp' : P ≤ 1 := by linarith only [(le_min_iff.mp hb).1, hR, hy, hl]
  obtain ⟨hg, hg', -, -⟩ := self_wd_gradient hr hx he hs hN (by norm_num) (ha' hm) ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lo hi
    rcases le_total x 0.025 with h | h
    · obtain ⟨h₁, h₂⟩ := w₁ lo h
      exact self_wd_cubic_first hN hp' (ha' h₁) (hB h₂) hg hg' (d₁ lo h).1 (d₁ lo h).2
    · obtain ⟨h₁, h₂⟩ := w₂ h hi
      exact self_wd_cubic_second hN hp' (ha' h₁) (hB h₂) hg hg' (d₂ h hi).1 (d₂ h hi).2
  · intro lo hi
    obtain ⟨h₁, h₂⟩ := w₃ lo hi
    exact self_wd_cubic_third hN hp' (ha' h₁) (hB h₂) hg hg' (d₃ lo hi).1 (d₃ lo hi).2
  · intro lo hi
    have hA := ha' (a₃ lo hi)
    have g := self_wd_gradient hr hx he hs hN (by norm_num) hA ha
    obtain ⟨h₁, h₂⟩ := g.2.2.1 lo
    obtain ⟨h₃, h₄⟩ := d₄ lo hi
    exact self_wd_quadratic_third hN hs hA h₁ h₂ h₃ h₄
  · intro lo hi
    have hA := ha' (a₄ lo hi)
    have g := self_wd_gradient hr hx he hs hN (by norm_num) hA ha
    obtain ⟨h₁, h₂⟩ := g.2.2.2 lo
    obtain ⟨h₃, h₄⟩ := d₅ lo hi
    exact self_wd_quadratic_fourth hN hs hA h₁ h₂ h₃ h₄
  · intro lo hi
    have hA := ha' (a₅ lo hi)
    have g := self_wd_gradient hr hx he hs hN (by norm_num) hA ha
    obtain ⟨h₁, h₂⟩ := g.2.2.2 (by linarith only [lo])
    obtain ⟨h₃, h₄⟩ := d₆ lo (by linarith only [hi])
    exact self_wd_quadratic_fifth hN hs hA h₁ h₂ h₃ h₄
  · intro lo hi
    have hA := ha' (a₆ lo hi)
    have g := self_wd_gradient hr hx he hs hN (by norm_num) hA ha
    obtain ⟨h₁, h₂⟩ := g.2.2.2 (by linarith only [lo])
    obtain ⟨h₃, h₄⟩ := d₆ (by linarith only [lo]) hi
    simpa only [one_mul] using self_wd_quadratic_sixth hN hs hA h₁ h₂ h₃ h₄
  · intro lo hi
    have hA := ha' (a₇ lo hi)
    have g := self_wd_gradient hr hx he hs hN (by norm_num) hA ha
    obtain ⟨h₁, h₂⟩ := g.2.2.2 (by linarith only [lo])
    obtain ⟨h₃, h₄⟩ := d₇ lo hi
    simpa only [one_mul] using self_wd_quadratic_seventh hN hs hA h₁ h₂ h₃ h₄

end HarmonicMap
