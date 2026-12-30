module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Averaging a single active correction over tied axes

III.1.15, `main.tex` lines 8039–8058. If the active axis is tied with
another one, averaging preserves every weighted linear term and reduces
each nonnegative weighted quadratic term by at least a factor of two.
-/

public section

namespace HarmonicMap

/-- The quadratic savings for a single correction on a repeated axis.
The weights may depend arbitrarily on the squared singular value. -/
theorem self_tie_single {x p : Fin 7 → ℝ} {k j : Fin 7} (hjk : j ≠ k)
    (hx : x j = x k) (hk : ∀ i, i ≠ k → p i = 0) (hp : 0 ≤ p k) :
    let F := fun i => Finset.univ.filter fun r => x r = x i
    let v := fun i => (∑ r ∈ F i, p r) / ((F i).card : ℝ)
    (∀ f : ℝ → ℝ, ∑ i, f (x i) * v i = ∑ i, f (x i) * p i) →
    ∀ f : ℝ → ℝ, 0 ≤ f (x k) →
      ∑ i, f (x i) * v i ^ 2 ≤ (∑ i, f (x i) * p i ^ 2) / 2 := by
  intro F v havg f hf
  have hzero (i : Fin 7) (hi : x i ≠ x k) : v i = 0 := by
    unfold v
    rw [Finset.sum_eq_zero, zero_div]
    intro r hr
    apply hk
    rintro rfl
    exact hi (Finset.mem_filter.mp hr).2.symm
  have hcard : 2 ≤ (F k).card := by
    have hh : ({j, k} : Finset (Fin 7)) ⊆ F k := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [F, hx]
    simpa [hjk] using Finset.card_le_card hh
  have hvk : v k ≤ p k / 2 := by
    have h2 : (2 : ℝ) ≤ (F k).card := by exact_mod_cast hcard
    unfold v
    rw [Finset.sum_eq_single k]
    · exact div_le_div_of_nonneg_left hp (by norm_num) h2
    · exact fun r _ hr => hk r hr
    · simp [F]
  have he (i : Fin 7) : f (x i) * v i ^ 2 = v k * (f (x i) * v i) := by
    by_cases hi : x i = x k
    · have heq : v i = v k := by simp only [v, F, hi]
      rw [heq]
      ring
    · rw [hzero i hi]
      ring
  simp only [he, ← Finset.mul_sum, havg f]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
  · linarith only [mul_le_mul_of_nonneg_right hvk (mul_nonneg hf hp)]
  · intro i _ hi
    simp [hk i hi]
  · simp
  · intro i _ hi
    simp [hk i hi]
  · simp

end HarmonicMap
