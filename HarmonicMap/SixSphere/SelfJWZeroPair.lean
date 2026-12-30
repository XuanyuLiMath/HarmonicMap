module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise gain without the diagonal adjustment

III.1.11, `main.tex` lines 7184–7198. With `Z = 0` the two contributions
to (JW) combine into a single fraction in the pair ratio. Its denominator
is largest at ratio one.
-/

public section

namespace HarmonicMap

private theorem jw_pair_fraction {K R v : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hR' : R ≤ 1) (hv : 0 ≤ v) :
    K * ((1 + 2 * v) / (9 + 6 * v)) * R ≤
      K * (R / (8 + R)) + K * (R * (12 * v) / ((8 + R) * (8 + 4 * v + (1 + 2 * v) * R))) := by
  have hp : 0 < 8 + 4 * v + (1 + 2 * v) * R := by positivity
  have hd : 8 + 4 * v + (1 + 2 * v) * R ≤ 9 + 6 * v := by
    linarith only [mul_le_mul_of_nonneg_left hR' (show 0 ≤ 1 + 2 * v by positivity)]
  calc
    _ ≤ K * ((1 + 2 * v) / (8 + 4 * v + (1 + 2 * v) * R)) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hp hd) hK) hR
    _ = _ := by field_simp; ring

/-- The pairwise estimate (JW0), allowing equal and vanishing axes. -/
theorem self_jw_zero_pair {X Y β : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hβ : 0 ≤ β) (A a : ℝ) :
    let L := a * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X))
    let D := 1 + (52.5 * β / 3.96) / 5 * (Y * a ^ 2 / (X + 2 * Y) + X * a ^ 2 / (Y + 2 * X))
    let R := 4 * X * Y / (X + Y) ^ 2
    let N := 245 * β / 12
    let v := 175 * β * a ^ 2 / 66
    0.308 * (3 - 2 * A) ^ 2 / 3 * ((1 + 2 * v) / (9 + 6 * v)) * R ≤
      0.308 * (3 - 2 * A) ^ 2 / 3 * (X * Y / ((X + 2 * Y) * (Y + 2 * X))) +
        N * R * L ^ 2 / (4 * D) := by
  intro L D R N v
  rcases hx.eq_or_lt with h | h
  · simp [R, ← h]
  have h₀ : 0 < X + Y := by positivity
  have h₁ : 0 < X + 2 * Y := by positivity
  have h₂ : 0 < Y + 2 * X := by positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hR' : R ≤ 1 := by
    unfold R
    rw [div_le_iff₀ (sq_pos_of_pos h₀)]
    linarith only [sq_nonneg (X - Y)]
  have h8 : 8 + R = 4 * (X + 2 * Y) * (Y + 2 * X) / (X + Y) ^ 2 := by
    unfold R
    field_simp
    ring
  have hh : X * Y / ((X + 2 * Y) * (Y + 2 * X)) = R / (8 + R) := by
    rw [h8]
    unfold R
    field_simp
  have hL : L = a * (3 - 2 * A) * 4 / (5 * (8 + R)) := by
    rw [h8]
    unfold L
    field_simp
  have hD : (8 + R) * D = 8 + 4 * v + (1 + 2 * v) * R := by
    rw [h8]
    unfold R D v
    field_simp
    ring
  let K := 0.308 * (3 - 2 * A) ^ 2 / 3
  have hN : N * R * L ^ 2 / (4 * D) =
      K * (R * (12 * v) / ((8 + R) * ((8 + R) * D))) := by
    rw [hL]
    unfold K N v
    have hD0 : 0 < D := by unfold D; positivity
    field_simp
    ring
  rw [hh, hN, hD]
  exact jw_pair_fraction (by positivity) hR hR' (by unfold v; positivity)

end HarmonicMap
