module

public import HarmonicMap.Defs.SelfFEForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower potential for the odd angular average

III.5D.4 of `main.tex`, (FO3). Add the two derivative contributions
to (5C.1), then subtract the costs independent of the pivots.
-/

public section

namespace HarmonicMap

/-- The two lower bounds in radius coordinates, with the original potential. -/
theorem self_fo_potential {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℝ) :
    let s := r ^ 2
    let x := 1 - s
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let D₀ := r * (39.6812 - 9.8865 * x)
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let V := -5 * A - D₀ - 5 * lam + (5 / 6) * V₀
    let W := V + 6.3536 * (8 + 8 * s) + 1.14 * (10 * s ^ 2 + 72 * s / 7)
    7.72 - 29.8 * r + 48.9 * s ≤ W ∧
      (10.59 - 5.76 * p ^ 2) * s - 2.522 ≤
        W - (1 + 6 * s + 0.09 + 2 * x + (3.26 + 5.76 * p ^ 2) * s) := by
  intro s x k lam A D₀ V₀ V W
  let A₁ : ℝ := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) - 6 * 1.14
  have he : V = -5 * A₁ - 14.025 - 29.7947 * r - 10.691875 * s - 9.8865 * r ^ 3 -
      2.95375 * s ^ 2 - 0.116875 * s ^ 3 := by
    unfold V A D₀ lam V₀ k x s A₁
    ring
  have hs : 0 ≤ s := sq_nonneg r
  have hs' : s ≤ 1 := pow_le_one₀ hr hr'
  have h₁ : 7.72 - 29.8 * r + (51.84 - 9.8865 * r + 8.329 * s) * s ≤ W := by
    unfold W
    rw [he, show r ^ 3 = r * s by unfold s; ring]
    unfold A₁
    linarith only [hr, hs, sq_nonneg s, mul_le_mul_of_nonneg_left hs' (sq_nonneg s)]
  have h₂ : 48.9 ≤ 51.84 - 9.8865 * r + 8.329 * s := by
    unfold s
    linarith only [hr, sq_nonneg (r - 0.594)]
  have h : 7.72 - 29.8 * r + 48.9 * s ≤ W :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ hs)).trans h₁
  refine ⟨h, ?_⟩
  unfold x
  unfold s at h ⊢
  linarith only [h, sq_nonneg (r - 0.48), sq_nonneg r]

/-- The bound after costs, in the signed height variable used in the radial integral. -/
theorem self_fo_potential_height {t : ℝ} (ht : 0 ≤ 1 - t ^ 2) (p : ℝ) :
    let s := 1 - t ^ 2
    (10.59 - 5.76 * p ^ 2) * s - 2.522 ≤
      selfFEPotential t + 6.3536 * (8 + 8 * s) + 1.14 * (10 * s ^ 2 + 72 * s / 7) -
        (1 + 6 * s + 0.09 + 2 * t ^ 2 + (3.26 + 5.76 * p ^ 2) * s) := by
  have hr : Real.sqrt (1 - t ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have h := (self_fo_potential (Real.sqrt_nonneg _) hr p).2
  rw [Real.sq_sqrt ht, sub_sub_cancel] at h
  exact h

end HarmonicMap
