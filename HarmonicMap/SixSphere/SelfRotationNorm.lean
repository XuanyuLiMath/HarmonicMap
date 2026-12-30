module

public import HarmonicMap.SixSphere.SelfStressLarge
import Mathlib.Algebra.BigOperators.Fin

/-!
# Size of the rotation coefficients

III.1.18, `main.tex` lines 8655–8670 and 8800–8818. On the first six
axes the sum of the squared pair differences is 42 times the centered
variance. The ratio on every such pair lies between .684 and one.
-/

open Finset

public section

namespace HarmonicMap

/-- The sum of squared differences over unordered pairs is six times
the sum of squared deviations from the mean. -/
theorem self_rotation_six_mass {x : Fin 6 → ℝ} {y v : ℝ} (hs : ∑ i, x i = 6 * y)
    (hv : ∑ i, (x i - y) ^ 2 = 7 * v) :
    (∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2) = 42 * v := by
  have hz : ∑ i, (x i - y) = 0 := by
    rw [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, sub_self]
  let g := fun i j => (x i - y) ^ 2 - (x i - y) * (x j - y)
  calc
    _ = ∑ i, ∑ j, g i j := by
      rw [self_pair_sum g (by intro i; unfold g; ring)]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold g; ring
    _ = _ := by
      simp only [g, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hv]
      ring

/-- A zero last column restricts the upper-triangle mass to the first six axes. -/
theorem self_rotation_first_six (w : Fin 7 → Fin 7 → ℝ)
    (hl : ∀ i, w i (Fin.last 6) = 0) :
    (∑ i, ∑ h ∈ Ioi i, w i h ^ 2) =
      ∑ i : Fin 6, ∑ h ∈ Ioi i, w i.castSucc h.castSucc ^ 2 := by
  have h {n : ℕ} (i : Fin n) : Ioi i = univ.filter fun j => i < j := by ext; simp
  have hlast (i : Fin 6) : i.castSucc < Fin.last 6 := i.isLt
  have hnot (i : Fin 7) : ¬ Fin.last 6 < i := not_lt.mpr (Fin.le_last i)
  simp only [h, sum_filter, Fin.sum_univ_castSucc (n := 6), Fin.castSucc_lt_castSucc_iff,
    hlast, hnot, ite_true, ite_false, sum_const_zero, add_zero, hl, zero_pow (by decide : 2 ≠ 0)]

/-- The skew rotation array supported on the first six axes, with bounds on
each entry and on the full upper-triangle mass, including zero variance. -/
theorem self_rotation_norm {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hanti : Antitone x)
    (hx : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.16)
    (h₆ : 0.53 ≤ x 5) (hX : x 0 ≤ 1.89) :
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    (∀ i h, w i h = -w h i) ∧ (∀ i, w i (Fin.last 6) = 0) ∧
      (∀ i h, w i h ^ 2 ≤ (x i - x h) ^ 2) ∧ 42 * 0.684 * v ≤ A ∧ A ≤ 42 * v := by
  intro v w A
  let R := fun i h => 4 * x i * x h / (x i + x h) ^ 2
  have hx₀ (i) := hx.trans (hanti (Fin.le_last i))
  have hr (i h) : 0 ≤ R i h :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hx₀ i)) (hx₀ h)) (sq_nonneg _)
  have hw (i h) : w i h = -w h i := by
    change (if i = Fin.last 6 ∨ h = Fin.last 6 then 0 else (x i - x h) * Real.sqrt (R i h)) =
      -(if h = Fin.last 6 ∨ i = Fin.last 6 then 0 else (x h - x i) * Real.sqrt (R h i))
    simp only [or_comm, show R h i = R i h by unfold R; ring]
    split <;> ring
  have hw₀ (i) : w i (Fin.last 6) = 0 := ite_eq_left (Or.inr rfl)
  have hw' (i h) : w i h ^ 2 ≤ (x i - x h) ^ 2 := by
    have hR : R i h ≤ 1 := div_le_one_of_le₀ (by linarith only [sq_nonneg (x i - x h)])
      (sq_nonneg _)
    unfold w
    split
    · rw [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [mul_pow, Real.sq_sqrt (hr i h)]
      exact mul_le_of_le_one_right (sq_nonneg _) hR
  let y := (7 - x (Fin.last 6)) / 6
  let z := fun i : Fin 6 => x i.castSucc
  have hz : ∑ i, z i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold z y
    linarith only [hs]
  have hv : ∑ i, (z i - y) ^ 2 = 7 * v := (self_ea_split hs (hl.trans (by norm_num))).1
  have hmass := self_rotation_six_mass hz hv
  have hA : A = ∑ i : Fin 6, ∑ h ∈ Ioi i, w i.castSucc h.castSucc ^ 2 :=
    self_rotation_first_six w hw₀
  refine ⟨hw, hw₀, hw', ?_, ?_⟩
  · rw [mul_right_comm, ← hmass, hA, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun h hh => ?_
    have hle : h.castSucc ≤ (5 : Fin 7) := Nat.le_of_lt_succ h.isLt
    have hR : 0.684 ≤ R i.castSucc h.castSucc :=
      le_trans (by norm_num) (self_stress_ratio_endpoint (by norm_num) (h₆.trans (hanti hle))
        (hanti (Fin.castSucc_lt_castSucc_iff.mpr (mem_Ioi.mp hh)).le)
        ((hanti (Fin.zero_le _)).trans hX))
    have hne (j : Fin 6) : j.castSucc ≠ Fin.last 6 := (show j.castSucc < Fin.last 6 from j.isLt).ne
    unfold w
    rw [ite_eq_right (not_or.mpr ⟨hne i, hne h⟩), mul_pow, Real.sq_sqrt (hr _ _)]
    exact mul_le_mul_of_nonneg_left hR (sq_nonneg _)
  · rw [hA, ← hmass]
    exact sum_le_sum fun i _ => sum_le_sum fun h _ => hw' i.castSucc h.castSucc

end HarmonicMap
