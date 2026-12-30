module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-axis trial for (G10)

III.1.17, `main.tex` lines 8573–8596. Give the last two axes a common
coefficient so the first weighted sum is .05. The bound .53 on both
axes permits replacing the linear gain factor by 1.255.
-/

public section

namespace HarmonicMap

private theorem g_ten_row {x p : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.53) (hp : 0 ≤ p) :
    (1 - x) * 1.255 * (x * p) - (1.731 + 1.631 * x) * (x * p ^ 2) ≤
      (1 - x) * (1.14 + 0.176 / (1 + x)) * (x * p) -
        (1.731 + 1.631 * x) * (x * p ^ 2) := by
  have hc : 0.115 ≤ 0.176 / (1 + x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hx']
  exact sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [hc]) (by linarith only [hx']))
    (mul_nonneg hx hp)) le_rfl

private theorem g_ten_gain {a l : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.53)
    (hl : 0 ≤ l) (hl' : l ≤ 0.53) (hb : 0 < a + l) :
    let b := a + l
    let w := (a ^ 2 + l ^ 2) / b
    let r := 0.05 / b
    0.06394 - 0.06275 * w - (0.00433 + 0.00408 * w) / b ≤
      0.476 * (0.05 : ℝ) ^ 2 +
        ((1 - a) * (1.14 + 0.176 / (1 + a)) * (a * r) - (1.731 + 1.631 * a) * (a * r ^ 2) +
         ((1 - l) * (1.14 + 0.176 / (1 + l)) * (l * r) - (1.731 + 1.631 * l) * (l * r ^ 2))) := by
  intro b w r
  have hr : 0 ≤ r := div_nonneg (by norm_num) hb.le
  have hw : 0 ≤ w := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hb.le
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (g_ten_row ha ha' hr) (g_ten_row hl hl' hr)))
  calc
    _ ≤ 0.06394 - 0.06275 * w - (0.0043275 + 0.0040775 * w) / b := by
      exact sub_le_sub le_rfl (div_le_div_of_nonneg_right (by linarith only [hw]) hb.le)
    _ = _ := by
      unfold w r b
      field_simp
      ring

/-- A trial on the two smallest axes, with its moments and gain in (G10). -/
theorem self_g_ten_test {x : Fin 7 → ℝ} (ha : Antitone x) (hx : ∀ i, 0 ≤ x i)
    (hx' : x 5 < x 4) (h₆ : x 5 ≤ 0.53) (hb : 0.418 ≤ x 5 + x (Fin.last 6)) :
    let b := x 5 + x (Fin.last 6)
    let w := (x 5 ^ 2 + x (Fin.last 6) ^ 2) / b
    ∃ p : Fin 7 → ℝ, (∀ i j, x j ≤ x i → p i ≤ p j) ∧ (∀ i, 0 ≤ p i) ∧
      (∀ i, p i ≤ 0.22) ∧ (∀ i, 1 < x i → p i = 0) ∧
      (∑ i, x i * p i) = 0.05 ∧ (∑ i, x i * p i ^ 2) = 0.0025 / b ∧
      0.06394 - 0.06275 * w - (0.00433 + 0.00408 * w) / b ≤
        0.476 * (0.05 : ℝ) ^ 2 + ∑ i, ((1 - x i) * (1.14 + 0.176 / (1 + x i)) *
          (x i * p i) - (1.731 + 1.631 * x i) * (x i * p i ^ 2)) := by
  intro b w
  have hb0 : 0 < b := by unfold b; linarith only [hb]
  have hl : x (Fin.last 6) ≤ x 5 := ha (Fin.le_last 5)
  let r := 0.05 / b
  have hr : 0 ≤ r := div_nonneg (by norm_num) hb0.le
  have hr' : r ≤ 0.22 := by
    apply (div_le_iff₀ hb0).mpr
    unfold b
    linarith only [hb]
  let p := fun i => if x i ≤ x 5 then r else 0
  have hp (i : Fin 7) : 0 ≤ p i := by
    unfold p
    split
    · exact hr
    · exact le_rfl
  have hp5 : p 5 = r := ite_eq_left le_rfl
  have hp6 : p (Fin.last 6) = r := ite_eq_left hl
  have hpre (i : Fin 5) : p i.castSucc.castSucc = 0 := by
    have hi : i.castSucc.castSucc ≤ (4 : Fin 7) := Nat.le_of_lt_succ i.isLt
    exact ite_eq_right (not_le.mpr (hx'.trans_le (ha hi)))
  have hsum (f : Fin 7 → ℝ) (hf : ∀ i : Fin 5, f i.castSucc.castSucc = 0) :
      ∑ i, f i = f 5 + f (Fin.last 6) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [hf, Finset.sum_const_zero, zero_add]
    rfl
  refine ⟨p, ?_, hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : x i ≤ x 5
    · simp [p, hi, hij.trans hi]
    · unfold p
      rw [ite_eq_right hi]
      exact hp j
  · intro i
    unfold p
    split
    · exact hr'
    · norm_num
  · intro i hi
    exact ite_eq_right (by linarith only [hi, h₆])
  · rw [hsum, hp5, hp6, ← add_mul]
    · exact mul_div_cancel₀ _ hb0.ne'
    · intro i
      rw [hpre, mul_zero]
  · rw [hsum, hp5, hp6, ← add_mul]
    · change b * (0.05 / b) ^ 2 = _
      field_simp
      norm_num
    · intro i
      rw [hpre]
      ring
  · rw [hsum, hp5, hp6]
    · exact g_ten_gain (hx 5) h₆ (hx _) (hl.trans h₆) hb0
    · intro i
      rw [hpre]
      ring

end HarmonicMap
