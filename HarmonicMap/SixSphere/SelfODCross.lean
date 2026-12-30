module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The mixed coefficient in the symmetric source

III.7D.3 of `main.tex`. The combined slope β + κ is positive, so
the two endpoint estimates can use the same value of d in both terms.
-/

open Set

public section

namespace HarmonicMap

/-- The interval for half the mixed coefficient in (FI24). -/
theorem self_od_cross {p ρ A B l r d α β κ γ : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ ρ) (hb : 0 ≤ B) (hl : 0 ≤ l)
    (hd : d ∈ Icc l r) (ha : α ∈ Icc (-A) B) (he : β ∈ Icc 21.69 79.2)
    (hk : |κ| ≤ 7.44 * p) (hm : 14 ≤ β + κ) (hg : γ ∈ Icc (-0.45) 35.6) :
    let L := min (21.69 * (l - ρ * A)) (79.2 * (l - ρ * A)) - 7.44 * p * (l + 2.55 * ρ)
    let R := 79.2 * (r + ρ * B) + 7.44 * p * (r + 2.55 * ρ)
    (d + ρ * α) * β + (d + ρ * γ / 14) * κ ∈ Icc L R := by
  intro L R
  have hβ : 0 ≤ β := by linarith only [he.1]
  have hsum : 0 ≤ β + κ := by linarith only [hm]
  have hmono : Monotone (fun x => (x + ρ * α) * β + (x + ρ * γ / 14) * κ) := by
    intro x y hxy
    linarith only [mul_le_mul_of_nonneg_right hxy hsum]
  have hκ (x : ℝ) (hx : 0 ≤ x) :
      |(x + ρ * γ / 14) * κ| ≤ 7.44 * p * (x + 2.55 * ρ) := by
    rw [mul_comm, abs_mul]
    refine mul_le_mul hk (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _) (by positivity)
    · linarith only [hx, hr, mul_le_mul_of_nonneg_left hg.1 hr]
    · linarith only [hr, mul_le_mul_of_nonneg_left hg.2 hr]
  have h₁ : min (21.69 * (l - ρ * A)) (79.2 * (l - ρ * A)) ≤ (l + ρ * α) * β := by
    refine le_trans (b := β * (l - ρ * A)) ?_ ?_
    · rcases le_total 0 (l - ρ * A) with h | h
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right he.1 h)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right he.2 h)
    · linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha.1 hr) hβ]
  have h₀ := hl.trans (hd.1.trans hd.2)
  have h₂ : (r + ρ * α) * β ≤ 79.2 * (r + ρ * B) := by
    rw [mul_comm (79.2 : ℝ)]
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha.2 hr))
      he.2 hβ (by positivity)
  constructor
  · refine le_trans ?_ (hmono hd.1)
    unfold L
    linarith only [h₁, (abs_le.mp (hκ l hl)).1]
  · exact (hmono hd.2).trans (add_le_add h₂ (abs_le.mp (hκ r h₀)).2)

end HarmonicMap
