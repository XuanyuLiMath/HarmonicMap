module

public import HarmonicMap.SixSphere.SelfFIFourRates
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The constant in the spherical inequality

III.3D.2, `main.tex` lines 12995–13028. Use the signed cubic
coefficient simultaneously in the squared forcing estimate and
in the numerator coming from the angular-three projection.
-/

public section

namespace HarmonicMap

/-- The denominator left by the cubic completion is strictly positive. -/
theorem self_fi_denominator {v : ℝ} (hv : 0 ≤ v) (hv' : v < 0.059) :
    let D := 16.70 - 20.1 * Real.sqrt v - 37.7 * v
    9.589 < D ∧ D ≤ 16.70 := by
  intro D
  have hm : Real.sqrt v ≤ 0.243 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.le.trans (by norm_num)⟩
  unfold D
  constructor <;> linarith only [hv, hv', hm, Real.sqrt_nonneg v]

/-- The scalar combination of (RE13), (RE14) and (FI3) giving (FI4). -/
theorem self_fi_four_sum {s ℓ v η D w p N X : ℝ}
    (hs : 0 ≤ s) (hl : 0 ≤ ℓ) (hv : 0 ≤ v) (hη : |η| ≤ 0.48)
    (hd : 9.589 ≤ D) (hw : 0 ≤ w)
    (hn : N ≤ s * v * (0.708 - 1932 / 693 * η + 6.72 * p ^ 2))
    (hx : X ≤ s * v * (18.8 + 8.4 * η)) :
    let k : ℝ := 99 / 128
    let d := 15.36 - 12.9 * v
    let l := s * ℓ
    let C := N / D + Real.sqrt (16 * s / 6237) ^ 2 *
      (2 * k * (11.5 * (7 - ℓ) + 31.5 * v) -
        k ^ 2 * (d * (7 - ℓ) + 7 * (38 / 13) * v - 3.44 * (7 * v) * ((7 - ℓ) / 6 + η)))
    let K := C - 0.02577 * s - 3.112 * s * v + (0.0606 + 1.034 * v) * l
    K + w * X ≤ 0.1288 * s + (0.0386 + 1.01 * v) * l +
      s * v * (-2.836 + 18.8 * w + (0.708 + 6.72 * p ^ 2) / D +
        (0.037 + 8.4 * w - 2.788 / D) * η + 0.0002) := by
  intro k d l C K
  have hd₀ : 0 ≤ D := le_trans (by norm_num) hd
  have h := mul_le_mul_of_nonneg_left (self_fi_four_rates hl hv hη hd) hs
  have h₁ := div_le_div_of_nonneg_right hn hd₀
  have h₂ := mul_le_mul_of_nonneg_left hx hw
  unfold K C l d k
  rw [Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv] at h h₁ ⊢
  linarith only [h, h₁, h₂]

end HarmonicMap
