module

public import HarmonicMap.SixSphere.SelfEvenTenFinish
public import HarmonicMap.SixSphere.SelfEvenTenRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combining the scalar and skew costs for (RE10)

III.3C.4, `main.tex` lines 12799–12812. The zonal part of the skew
square cancels the reserved zonal term. The two remaining rates
are precisely the costs included in the final determinant.
-/

public section

namespace HarmonicMap

/-- The scalar block, skew square and signed pairing yield the combined lower bound. -/
theorem self_even_ten_combine {m ℓ P D O Q A S N I : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hP : 0 ≤ P) (hD : 0 ≤ D) (hO : 0 ≤ O) (hQ₀ : 0 ≤ Q) (hQ : Q ^ 2 = D ^ 2 + O ^ 2) :
    let K := 27.636 + 20.5 * m
    let h := (176 : ℝ) / 9
    let u := m / 0.243
    (4.8 + 15 * ℓ + h ^ 2 * 0.312 * m ^ 2 / K) * P ^ 2 +
      (23.4 * (1 - u) + 13.08 * u) * D ^ 2 - 2 * (1.35 * u) * P * D +
      (23.4 * (1 - u) + 17.10 * u) * O ^ 2 ≤ A - S / K →
    N ≤ 0.312 * m ^ 2 * P ^ 2 + 1.764 * m ^ 2 * Q ^ 2 + 2 * 0.095 * m ^ 2 * P * Q →
    2 * h * I / K ≤ 1.185 * u * O ^ 2 + 3.39 * u * D * O + 2 * (0.46 * u) * P * O →
    (4.8 + 15 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 - m * 12.4 * P * Q ≤
      A - (S + 2 * h * I + h ^ 2 * N) / K := by
  intro K h u hA hN hI
  have hK : 0 < K := by unfold K; positivity
  have hr : h ^ 2 * 1.764 * m ^ 2 / K ≤ 1.223 * u :=
    (self_even_ten_rates hm hm' (le_refl 0) (by norm_num)).1
  have hs : h ^ 2 * 0.095 * m ^ 2 / K ≤ 0.068 * u := self_even_ten_skew_rate hm hm'
  have hn : h ^ 2 * N / K ≤ h ^ 2 * 0.312 * m ^ 2 / K * P ^ 2 +
      1.223 * u * Q ^ 2 + 2 * (0.068 * u) * P * Q := by
    have hn₀ := mul_le_mul_of_nonneg_left hN (div_nonneg (sq_nonneg h) hK.le)
    have hr' := mul_le_mul_of_nonneg_right hr (sq_nonneg Q)
    have hs' := mul_le_mul_of_nonneg_right hs (mul_nonneg hP hQ₀)
    simp only [div_eq_mul_inv] at hn₀ hr' hs' ⊢
    linarith only [hn₀, hr', hs']
  have hf := self_even_ten_finish hm hm' hP hD hO hQ₀ hQ
  rw [add_div, add_div]
  unfold u at hA hI hn
  linarith only [hf, hA, hI, hn]

end HarmonicMap
