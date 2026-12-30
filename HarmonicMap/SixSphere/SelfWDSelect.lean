module

public import HarmonicMap.Defs.SelfWDFees
public import HarmonicMap.SixSphere.SelfWDPrice
import Mathlib.Tactic.Linarith

/-!
# Selecting the row of (WH12)

III.4E.4 of `main.tex`. The closed interval estimates allow
either value at a shared endpoint. This selection agrees with
the subdivision used later in III.4G.2.
-/

public section

namespace HarmonicMap

/-- The two piecewise prices satisfy both inequalities (4E.1). -/
theorem self_wd_select {r x R l y P j N σ : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (he : r ^ 2 = 1 - x)
    (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hp : 0 ≤ P) (hj : j ^ 2 ≤ 0.1104 * P)
    (hb : R + P + 1.63 * l ≤ min (1 - 0.414 * y) (1.825 - 1.568 * y))
    (hN : 0 ≤ N) (hs : 0 ≤ σ) (hJ : N ≤ min (selfWJA r * σ) (selfWJB r * P)) :
    let Q := 62.5 * j * (Real.sqrt (l * x) + 0.369 * Real.sqrt R)
    let E := selfWDD false r R l y (Q ^ 2 / 8)
    let O := selfWDD true r R l y (Q ^ 2 / 8)
    selfWDPair r N σ E O (selfWDHO x σ) (selfWDHE x) := by
  intro Q E O
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ :=
    self_wd_price hr hx he hR hl hl' hy hy' hp hj hb hN hs hJ
  unfold selfWDHO selfWDHE
  by_cases h₁ : x ≤ 0.1
  · rw [ite_eq_left h₁, ite_eq_left h₁]
    exact d₁ hx h₁
  rw [ite_eq_right h₁, ite_eq_right h₁]
  by_cases h₂ : x ≤ 0.4
  · rw [ite_eq_left h₂, ite_eq_left (show x ≤ 0.5 by linarith only [h₂])]
    exact d₂ (le_of_not_ge h₁) h₂
  rw [ite_eq_right h₂]
  by_cases h₃ : x ≤ 0.5
  · rw [ite_eq_left h₃, ite_eq_left h₃]
    exact d₃ (le_of_not_ge h₂) h₃
  rw [ite_eq_right h₃, ite_eq_right h₃]
  by_cases h₄ : x ≤ 0.7
  · rw [ite_eq_left h₄]
    exact d₄ (le_of_not_ge h₃) h₄
  rw [ite_eq_right h₄]
  by_cases h₅ : x ≤ 0.75
  · rw [ite_eq_left h₅]
    exact d₅ (le_of_not_ge h₄) h₅
  rw [ite_eq_right h₅]
  by_cases h₆ : x ≤ 0.8
  · rw [ite_eq_left h₆]
    exact d₆ (le_of_not_ge h₅) h₆
  rw [ite_eq_right h₆]
  exact d₇ (le_of_not_ge h₆) (by linarith only [he, sq_nonneg r])

end HarmonicMap
