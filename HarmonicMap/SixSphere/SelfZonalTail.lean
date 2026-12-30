module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the low zonal coefficients

III.2D.3, `main.tex` lines 11708–11728, (ER). Subtract the mass
series times the eigenvalue at the first remaining mode. The zero
coefficient there lets the energy sum start one parity step later.
-/

public section

namespace HarmonicMap

private theorem drop_odd {f : ℕ → ℝ} {S : ℝ} (h : HasSum f S)
    (hz : ∀ j, Odd j → f j = 0) : HasSum (fun i => f (2 * i)) S := by
  have hin : Function.Injective (fun i : ℕ => 2 * i) := mul_right_injective₀ two_ne_zero
  refine (hin.hasSum_iff (f := f) ?_).mpr h
  intro j hj
  apply hz j
  rw [← Nat.not_even_iff_odd]
  rintro ⟨k, rfl⟩
  exact hj ⟨k, two_mul k⟩

private theorem shifted {h : ℕ → ℝ} {S T : ℝ}
    (hs : HasSum (fun j => h j ^ 2) S)
    (ht : HasSum (fun j : ℕ => (j : ℝ) * (j + 3) * h j ^ 2) T) (c : ℝ) :
    HasSum (fun j : ℕ => ((j : ℝ) * (j + 3) - c) * h j ^ 2) (T - c * S) := by
  refine (ht.sub (hs.mul_left c)).congr_fun fun j => ?_
  ring

/-- The mass and energy tails for an even coefficient sequence. -/
theorem self_zonal_even_tail {h : ℕ → ℝ} {S T m Q : ℝ}
    (hs : HasSum (fun j => h j ^ 2) S)
    (ht : HasSum (fun j : ℕ => (j : ℝ) * (j + 3) * h j ^ 2) T)
    (hz : ∀ j, Odd j → h j = 0) (h₀ : h 0 ^ 2 = 4 / 5 * m ^ 2)
    (h₂ : h 0 ^ 2 + h 2 ^ 2 = Q) :
    HasSum (fun i => h (2 * i + 4) ^ 2) (S - Q) ∧
    HasSum (fun i : ℕ => ((2 * (i : ℝ) + 6) * (2 * i + 9) - 28) * h (2 * i + 6) ^ 2)
      (T - 28 * S + 8 * m ^ 2 + 18 * Q) := by
  have h₁ := hz 1 (by decide)
  have h₃ := hz 3 (by decide)
  have h₅ := hz 5 (by decide)
  have ho (j : ℕ) (hj : Odd j) : Odd (j + 4) ∧ Odd (j + 6) := by
    simp only [Nat.odd_iff] at hj ⊢
    omega
  constructor
  · have hm := (hasSum_nat_add_iff' 4).mpr hs
    norm_num [Finset.sum_range_succ, h₁, h₃] at hm
    rw [h₂] at hm
    refine drop_odd hm fun j hj => ?_
    simp [hz _ (ho j hj).1]
  · have he := (hasSum_nat_add_iff' 6).mpr (shifted hs ht 28)
    have hsum : T - 28 * S - ∑ i ∈ Finset.range 6, ((i : ℝ) * (i + 3) - 28) * h i ^ 2 =
        T - 28 * S + 8 * m ^ 2 + 18 * Q := by
      norm_num [Finset.sum_range_succ, h₁, h₃, h₅]
      linarith only [h₀, h₂]
    rw [hsum] at he
    have h' := drop_odd he fun j hj => by simp [hz _ (ho j hj).2]
    refine h'.congr_fun fun j => ?_
    push_cast
    ring

/-- The energy tail for an odd sequence with zero degree-one coefficient. -/
theorem self_zonal_odd_tail {h : ℕ → ℝ} {S T : ℝ}
    (hs : HasSum (fun j => h j ^ 2) S)
    (ht : HasSum (fun j : ℕ => (j : ℝ) * (j + 3) * h j ^ 2) T)
    (hz : ∀ j, Even j → h j = 0) (h₁ : h 1 = 0) :
    HasSum (fun i : ℕ => ((2 * (i : ℝ) + 5) * (2 * i + 8) - 18) * h (2 * i + 5) ^ 2)
      (T - 18 * S) := by
  have h₀ := hz 0 (by decide)
  have h₂ := hz 2 (by decide)
  have h₄ := hz 4 (by decide)
  have he := (hasSum_nat_add_iff' 5).mpr (shifted hs ht 18)
  have heq : (∑ i ∈ Finset.range 5, ((i : ℝ) * (i + 3) - 18) * h i ^ 2) = 0 := by
    norm_num [Finset.sum_range_succ, h₀, h₁, h₂, h₄]
  rw [heq, sub_zero] at he
  have ho (j : ℕ) (hj : Odd j) : Even (j + 5) := by
    rw [Nat.odd_iff] at hj
    rw [Nat.even_iff]
    omega
  have h' := drop_odd he fun j hj => by simp [hz _ (ho j hj)]
  refine h'.congr_fun fun j => ?_
  push_cast
  ring

end HarmonicMap
