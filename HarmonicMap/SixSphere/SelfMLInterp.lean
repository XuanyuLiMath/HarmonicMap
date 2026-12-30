module

public import HarmonicMap.SixSphere.SelfMLTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interpolation in the total moment parameter

III.7C.3 of `main.tex`. The cleared expression
exceeds the chord by a nonnegative multiple of T(25.2 − T).
-/

public section

namespace HarmonicMap

/-- The endpoint tests control the full interval of T, for arbitrary nonnegative g. -/
theorem self_ml_interp {g T k D F H P A : ℝ} (hg : 0 ≤ g)
    (ht : 0 ≤ T) (ht' : T ≤ 25.2) (h : selfMLCert k D F H P A) :
    let U := 5.30 * D - 0.00550 * max P 0
    let W := F + min H 0 + (5.65 - 0.098 * T) * D - 0.00110 * max P 0
    A * (g / (112 * g + 4 + T)) ≤ U * g + W := by
  intro U W
  obtain ⟨hk, hd, h₀, h₁⟩ := h
  have hh₀ := mul_le_mul_of_nonneg_left (self_ml_test hk hg h₀) (sub_nonneg.mpr ht')
  have hh₁ := mul_le_mul_of_nonneg_left (self_ml_test hk hg h₁) ht
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  unfold U W
  linarith only [hh₀, hh₁, hk, mul_nonneg hd.le (mul_nonneg ht (sub_nonneg.mpr ht'))]

end HarmonicMap
