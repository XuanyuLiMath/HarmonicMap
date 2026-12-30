module

public import HarmonicMap.SixSphere.SelfRESpread
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Converting the frame data to normalized singular values

III.3A.1 and III.3A.3, `main.tex` lines 11794–11807 and 12102–12120.
The singular values α are in original mass units. The six strong
values a are divided by the square root of the first mass.
-/

open Finset

public section

namespace HarmonicMap

/-- The relation between the squared Frobenius norm and p in (SM). -/
theorem self_re_scale_p {r V p : ℝ} (hp : p = 52 * r / 6.85)
    (hr : r ^ 2 = 6 / (7 * (75 * Real.pi / 256) ^ 2) * V) :
    V = 7 * (75 * Real.pi / 256) ^ 2 / 6 * (6.85 * p / 52) ^ 2 := by
  rw [show 6.85 * p / 52 = r by rw [hp]; ring, hr]
  have h := Real.pi_pos
  field_simp

/-- Normalized coefficients, variance and displacement of the six strong axes. -/
theorem self_re_frame {s : ℝ} {x α : Fin 7 → ℝ}
    (hs : 0 < s) (hw : (1 - s) / s ≤ 0.044)
    (hα : ∀ i, 0 ≤ α i) (hα₂ : ∀ i, α i ^ 2 = s * x i)
    (ha : Antitone x) (h₆ : 0.563 ≤ x 5) :
    let a := fun j : Fin 6 => Real.sqrt (x j.castSucc)
    let m := (∑ j : Fin 6, α j.castSucc) / 6
    let V := (∑ j : Fin 6, (α j.castSucc - m) ^ 2) / 7
    0.957 ≤ s ∧ (∀ i, α i = Real.sqrt s * Real.sqrt (x i)) ∧
      (∀ i, 0.75 < a i) ∧ 0 < ∑ i, a i ∧
      (∑ i, (a i - (∑ j, a j) / 6) ^ 2) = 7 * V / s := by
  intro a m V
  have hs' : 0.957 ≤ s := by linarith only [(div_le_iff₀ hs).mp hw]
  have hα' (i) : α i = Real.sqrt s * Real.sqrt (x i) := by
    rw [← Real.sqrt_mul hs.le, ← hα₂, Real.sqrt_sq (hα i)]
  have ha' (i : Fin 6) : 0.75 < a i := by
    have h : i.castSucc ≤ (5 : Fin 7) := by
      change i.val ≤ 5
      omega
    apply Real.lt_sqrt_of_sq_lt
    exact lt_of_lt_of_le (by norm_num) (h₆.trans (ha h))
  have hpos : 0 < ∑ i, a i :=
    sum_pos (fun i _ => lt_trans (by norm_num) (ha' i)) univ_nonempty
  refine ⟨hs', hα', ha', hpos, ?_⟩
  have hm : m = Real.sqrt s * ((∑ j, a j) / 6) := by
    unfold m
    simp only [hα', ← mul_sum, mul_div_assoc, a]
  have h (i : Fin 6) : (α i.castSucc - m) ^ 2 =
      s * (a i - (∑ j, a j) / 6) ^ 2 := by
    rw [hm, hα', ← mul_sub, mul_pow, Real.sq_sqrt hs.le]
  unfold V
  simp only [h, ← mul_sum]
  have he (z : ℝ) : 7 * (s * z / 7) / s = z := by field_simp
  exact (he _).symm

end HarmonicMap
