module

public import HarmonicMap.SixSphere.SelfEvenLimit
public import HarmonicMap.SixSphere.SelfEvenHead
public import HarmonicMap.Defs.SelfDE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The combined even series

III.3C.1, `main.tex` lines 12429–12469. Sum the bounds for the
two initial interactions and the higher tail. Restore the terms
at zero and two with their original signs.
-/

public section

namespace HarmonicMap

/-- Extract the first term of an even tail. -/
theorem self_even_one_term {F : ℕ → ℝ} (h : Summable F) (k : ℕ) :
    (∑' i : ℕ, F (2 * i + k)) = F k + ∑' i : ℕ, F (2 * i + (k + 2)) := by
  have ht : Summable (fun i : ℕ => F (2 * i + k)) :=
    h.comp_injective (i := fun i => 2 * i + k) (fun _ _ e => by simpa using e)
  rw [ht.tsum_eq_zero_add, Nat.mul_zero, zero_add]
  exact congrArg (F k + ·) (tsum_congr fun i => congrArg F (by omega))

/-- Extract two terms from the even tail at an arbitrary starting degree. -/
theorem self_even_two_terms {F : ℕ → ℝ} (h : Summable F) (k : ℕ) :
    (∑' i : ℕ, F (2 * i + k)) = F k + F (k + 2) + ∑' i : ℕ, F (2 * i + (k + 4)) := by
  rw [self_even_one_term h k, self_even_one_term h (k + 2), ← add_assoc]

/-- Expand each affine diagonal in terms of energy and mass. -/
theorem self_even_affine_sum {n : ℕ → ℝ} (hn : Summable n)
    (he : Summable (fun j => sphericalEigenvalue 6 j * n j)) (a b : ℝ) (k : ℕ) :
    (∑' i : ℕ, (a * sphericalEigenvalue 6 (2 * i + k) - b) * n (2 * i + k)) =
      a * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + k) * n (2 * i + k)) -
        b * (∑' i : ℕ, n (2 * i + k)) := by
  have hi : Function.Injective (fun i : ℕ => 2 * i + k) := fun _ _ e => by simpa using e
  have hi₁ : Summable (fun i => sphericalEigenvalue 6 (2 * i + k) * n (2 * i + k)) :=
    he.comp_injective hi
  have hi₂ : Summable (fun i => n (2 * i + k)) := hn.comp_injective hi
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hi₁.mul_left _).tsum_sub (hi₂.mul_left _)]
  exact tsum_congr fun i => by ring

/-- The scalar summation in (RE8) from degree four upwards. -/
theorem self_even_collect {n M C : ℕ → ℝ} {m H : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 0.243) (hH : 0.9045 ≤ H)
    (hn : ∀ j, 0 ≤ n j) (sn : Summable n) (se : Summable (fun j => sphericalEigenvalue 6 j * n j))
    (sM : Summable M) (sC : Summable C) (hM : M 4 ≤ 8 / 15 * 9.86 * n 4)
    (hC : C 4 ^ 2 ≤ 3.706 * (3.60 + 547 * m ^ 2) * n 4 * n 6)
    (ht : (∑' i : ℕ, M (2 * i + 6)) + 2 * (∑' i : ℕ, C (2 * i + 6)) ≤
      9.86 * (∑' i : ℕ, n (2 * i + 6)) + 2 * (63.3 * m * Real.sqrt (n 6 * n 8)) +
        ((1.406 + m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) * n (2 * i + 8)) -
          78.56 * (∑' i : ℕ, n (2 * i + 8))) - (67 + 27 * m) * n 8) :
    (1 - m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4)) +
      (22.8 * H + 4.95 + 20.5 * m) * n 4 ≤
      (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
      1.9 * ((12 * H + 10.5) * n 4 + (42 * H + 5.5) * n 6 +
        (∑' i : ℕ, (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) * n (2 * i + 8)) -
        12.51 * Real.sqrt (n 4 * n 6) - 10 * Real.sqrt (n 6 * n 8) -
        0.18 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) *
        Real.sqrt (n (2 * i + 8) * n (2 * i + 8 + 2)))) -
      (∑' i : ℕ, M (2 * i + 4)) - 2 * (∑' i : ℕ, C (2 * i + 4)) := by
  have hh := self_even_head hm hm' hH (hn 4) (hn 6) (hn 8) hC
  have hr := self_even_root hn se
  have ha := self_even_affine_sum sn se 1 6 4
  simp only [one_mul] at ha
  rw [self_even_one_term sn 6] at ht
  rw [self_even_one_term sM 4, self_even_one_term sC 4, ha, self_even_affine_sum sn se,
    self_even_two_terms sn 4,
    self_even_two_terms se 4, show sphericalEigenvalue 6 4 = 36 by norm_num [sphericalEigenvalue],
    show sphericalEigenvalue 6 (4 + 2) = 66 by norm_num [sphericalEigenvalue]]
  norm_num only [Nat.reduceAdd] at ht ⊢
  linarith only [hh, hr, ht, hM]

end HarmonicMap
