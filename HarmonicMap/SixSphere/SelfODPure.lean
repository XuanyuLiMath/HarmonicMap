module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pure coefficients in the symmetric source

III.7D.3 of `main.tex`. Compare the quadratic in α with its two
endpoint values before bounding the remaining terms in (FI24).
-/

open Set

public section

namespace HarmonicMap

/-- The diagonal bounds X₀ and V₀ on each of the first six axes. -/
theorem self_od_pure {p ρ A B l r d α β κ γ : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ ρ) (ha₀ : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ l)
    (hd : d ∈ Icc l r) (ha : α ∈ Icc (-A) B) (he : β ∈ Icc 21.69 79.2)
    (hk : |κ| ≤ 7.44 * p) (hg : γ ∈ Icc (-0.45) 35.6) :
    let X := max (A * (ρ * A - 2 * l)) (B * (ρ * B + 2 * r)) + 3.96 * ρ * p ^ 2
    let V := 6364 * ρ + 71.2 * r
    ρ * (α ^ 2 + κ ^ 2 / 14) + 2 * d * α ≤ X ∧
      ρ * (β ^ 2 + γ ^ 2 / 14) + 2 * d * γ ≤ V := by
  intro X V
  have hα : ρ * α ^ 2 + 2 * d * α ≤
      max (A * (ρ * A - 2 * l)) (B * (ρ * B + 2 * r)) := by
    rcases le_total 0 (ρ * (α + B) + 2 * d) with h | h
    · refine le_trans ?_ (le_max_right _ _)
      linarith only [mul_le_mul_of_nonneg_right ha.2 h, mul_le_mul_of_nonneg_right hd.2 hb]
    · have h' : ρ * (α - A) + 2 * d ≤ 0 := by
        linarith only [h, mul_nonneg hr ha₀, mul_nonneg hr hb]
      refine le_trans ?_ (le_max_left _ _)
      linarith only [mul_le_mul_of_nonpos_right ha.1 h', mul_le_mul_of_nonneg_right hd.1 ha₀]
  constructor
  · have hκ : κ ^ 2 ≤ (7.44 * p) ^ 2 := by
      rw [← sq_abs κ]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hk
    unfold X
    linarith only [hα, mul_le_mul_of_nonneg_left hκ hr, mul_nonneg hr (sq_nonneg p)]
  · have hβ : β ^ 2 ≤ 79.2 ^ 2 := sq_le_sq' (by linarith only [he.1]) he.2
    have hγ : γ ^ 2 ≤ 35.6 ^ 2 := sq_le_sq' (by linarith only [hg.1]) hg.2
    unfold V
    linarith only [hr, mul_le_mul_of_nonneg_left hβ hr, mul_le_mul_of_nonneg_left hγ hr,
      mul_le_mul_of_nonneg_left hg.2 (hl.trans hd.1), hd.2]

end HarmonicMap
