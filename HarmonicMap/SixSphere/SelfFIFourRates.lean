module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Coefficient bounds in the constant term of (FI4)

III.3D.2, `main.tex` lines 12995–13028. The two rounding errors
in the signed cubic moment have opposite coefficients. Bound the
direct term from below in η and the reciprocal term from above.
-/

public section

namespace HarmonicMap

/-- The scalar contribution to (FI4) before the squared forcing term. -/
theorem self_fi_four_rates {ℓ v η D : ℝ} (hl : 0 ≤ ℓ) (hv : 0 ≤ v)
    (hη : |η| ≤ 0.48) (hd : 9.589 ≤ D) :
    let k : ℝ := 99 / 128
    let d := 15.36 - 12.9 * v
    16 / 6237 * (2 * k * (11.5 * (7 - ℓ) + 31.5 * v) -
      k ^ 2 * (d * (7 - ℓ) + 7 * (38 / 13) * v - 3.44 * (7 * v) * ((7 - ℓ) / 6 + η))) -
      0.02577 - 3.112 * v + (0.0606 + 1.034 * v) * ℓ - v * (1932 / 693 * η) / D ≤
      0.1288 + (0.0386 + 1.01 * v) * ℓ +
        v * (-2.836 + (0.037 - 2.788 / D) * η + 0.0002) := by
  intro k d
  obtain ⟨h₁, h₂⟩ := abs_le.mp hη
  have he : η * D⁻¹ ≤ 0.051 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith only [hd] : 0 < D)]
    linarith only [hd, h₂]
  unfold k d
  rw [div_eq_mul_inv _ D, div_eq_mul_inv _ D]
  linarith only [hl, hv, mul_nonneg hv hl, mul_le_mul_of_nonneg_left h₁ hv,
    mul_le_mul_of_nonneg_left he hv]

end HarmonicMap
