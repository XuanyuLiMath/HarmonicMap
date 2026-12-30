module

public import HarmonicMap.Defs.SelfWRWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cost of the coupling to the odd remainder

III.4A.5, `main.tex` lines 13996–14040. For (WH19) use the affine
lower bound on the geometric mean directly in the two-variable
quadratic form. This keeps the estimate valid also when l vanishes.
-/

public section

namespace HarmonicMap

private theorem gp_charge_weight {e : ℝ} (he : 4.46 ≤ e) (x : ℝ) :
    (4.348 * e + 3.865) * (1 - x) * x ≤ e / 2 * x + (1.9 * e + 2.625) * (1 - x) := by
  let q := 0.974 * e + 0.62
  have hq : q ^ 2 ≤ e / 2 * (1.9 * e + 2.625) := by
    unfold q
    linarith only [he, sq_nonneg e]
  have h : 2 * q * x * (1 - x) ≤ e / 2 * x ^ 2 + (1.9 * e + 2.625) * (1 - x) ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < e / 2 by linarith only [he])
    linarith only [sq_nonneg (e / 2 * x - q * (1 - x)),
      mul_le_mul_of_nonneg_right hq (sq_nonneg (1 - x))]
  unfold q at h
  linarith only [h]

/-- The charge on the even trace fluctuation in (WH19), after clearing the weight. -/
theorem self_gp_charge {p l E : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 ≤ l) :
    let E₀ := 4.46 + 1.15 * p + 1.14 * p ^ 2
    E₀ ≤ E → 1.9 * E₀ + 2.625 ≤ 1.9 * E + 26.25 * l →
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      l * (1 - x) * x * selfWRU x ^ 2 ≤
        (37 - 10 * p) * l * (E / 2 * x + (1.9 * E + 26.25 * l) * (1 - x)) := by
  intro E₀ he he' x hx hx'
  have hs := sub_nonneg.mpr hx'
  have h₀ : 4.46 ≤ E₀ := by unfold E₀; linarith only [hp, sq_nonneg p]
  have hu : selfWRU x ^ 2 ≤ 845 := by
    have h : selfWRU x ≤ 29.062 := by unfold selfWRU; linarith only [hx']
    have hn : 0 ≤ selfWRU x := by unfold selfWRU; linarith only [hx]
    exact (pow_le_pow_left₀ hn h 2).trans (by norm_num)
  have hc : 845 ≤ (37 - 10 * p) * (4.348 * E₀ + 3.865) := by
    unfold E₀
    linarith only [hp, sq_nonneg p, sq_nonneg (83.82 * p - 23.785),
      mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hp')]
  calc
    _ ≤ l * (1 - x) * x * ((37 - 10 * p) * (4.348 * E₀ + 3.865)) :=
      mul_le_mul_of_nonneg_left (hu.trans hc) (mul_nonneg (mul_nonneg hl hs) hx)
    _ = (37 - 10 * p) * l * ((4.348 * E₀ + 3.865) * (1 - x) * x) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith only [hp']) hl)
      linarith only [gp_charge_weight h₀ x, mul_le_mul_of_nonneg_right he hx,
        mul_le_mul_of_nonneg_right he' hs]

end HarmonicMap
