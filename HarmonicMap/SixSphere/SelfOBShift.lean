module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The shift parallel to the symmetric matrix

III.7D.3 of `main.tex`. Split the change of the square into the
unperturbed shift and the signed weight. The same shift bounds give
the range of the diagonal entries in (FI24).
-/

open Set

public section

namespace HarmonicMap

/-- The negative parts of the two shifts pay for the change of the square. -/
theorem self_ob_shift {K φ₀ φ W t m W' : ℝ} (hk : 5.05 ≤ K) (hk' : K ≤ 12.35)
    (ha : φ₀ ∈ Icc (-0.763) 0.794) (hb : φ ∈ Icc (-1.13) 1.63)
    (he : φ * t = φ₀ * t + W) (hm : 0 ≤ m) (hm' : -(φ₀ * t) ≤ m)
    (hw : 0 ≤ W') (hw' : -W ≤ W') :
    t * (φ ^ 2 - 2 * K * φ) ≤ 25.5 * m + 26.6 * W' := by
  have h₁ : 2 * K - φ₀ ∈ Icc (0 : ℝ) 25.5 :=
    ⟨by linarith only [hk, ha.2], by linarith only [hk', ha.1]⟩
  have h₂ : 2 * K - φ₀ - φ ∈ Icc (0 : ℝ) 26.6 :=
    ⟨by linarith only [hk, ha.2, hb.2], by linarith only [hk', ha.1, hb.1]⟩
  calc
    _ = (2 * K - φ₀) * (-(φ₀ * t)) + (2 * K - φ₀ - φ) * (-W) := by
      rw [show W = φ * t - φ₀ * t by linarith only [he]]
      ring
    _ ≤ _ := add_le_add
      ((mul_le_mul_of_nonneg_left hm' h₁.1).trans (mul_le_mul_of_nonneg_right h₁.2 hm))
      ((mul_le_mul_of_nonneg_left hw' h₂.1).trans (mul_le_mul_of_nonneg_right h₂.2 hw))

/-- Bounds on the shifted coefficient and its contribution on each axis. -/
theorem self_ob_entry {p k φ E : ℝ} (hp : 0 ≤ p) (hk : 8.4 < k) (hk' : k < 9)
    (hb : φ ∈ Icc (-1.13) 1.63) (he : E ∈ Icc (-(0.402 * p ^ 2)) (0.095 * p ^ 2)) :
    k - φ ∈ Icc 6.77 10.13 ∧
      (k - φ) * (0.1203 * p) + E ∈ Icc (0.814 * p - 0.402 * p ^ 2)
        (1.22 * p + 0.095 * p ^ 2) := by
  have h : k - φ ∈ Icc 6.77 10.13 :=
    ⟨by linarith only [hk, hb.2], by linarith only [hk', hb.1]⟩
  refine ⟨h, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h.1 hp, hp, he.1]
  · linarith only [mul_le_mul_of_nonneg_right h.2 hp, hp, he.2]

end HarmonicMap
