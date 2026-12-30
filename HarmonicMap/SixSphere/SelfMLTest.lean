module

public import HarmonicMap.Defs.SelfML
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two endpoint inequalities in (FI29)

III.7C.3 of `main.tex`. Complete the square with the
negative part of the mixed coefficient. Only g ≥ 0 is needed.
-/

public section

namespace HarmonicMap

/-- Each scaled test retains the full stated margin at the endpoint. -/
theorem self_ml_test {k U W A T g : ℝ} (hk : 0 < k) (hg : 0 ≤ g)
    (ht : selfMLTest k U W A T) :
    0.623 * k ≤ (U * g + W) * (4 + T + 112 * g) - A * g := by
  let a := 112 * U
  let b := (4 + T) * U + 112 * W - A
  let c := (4 + T) * W
  obtain ⟨ha, hb⟩ := ht
  change 2.87 * k ≤ a at ha
  change min 0 b ^ 2 < 4 * a * (c - 0.623 * k) at hb
  have h : 0 < a := lt_of_lt_of_le (by positivity) ha
  have he : 0.623 * k ≤ a * g ^ 2 + b * g + c := by
    apply le_of_mul_le_mul_left _ h
    linarith only [hb, sq_nonneg (2 * a * g + min 0 b),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right 0 b) hg) h.le]
  unfold a b c at he
  linarith only [he]

end HarmonicMap
