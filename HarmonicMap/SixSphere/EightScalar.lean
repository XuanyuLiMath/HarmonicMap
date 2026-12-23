module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalar inequalities for the test with eight columns

`main.tex` lines 1301–1336: the lower bound for the constant `χ₀` of the test (E.10) and the bound
for one omitted column.
-/

@[expose] public section

namespace HarmonicMap

/-- The bound `χ₀ ≥ .99 + 5.6 M²`, `M² = B / s` (`main.tex` lines 1301–1309). The denominator is
estimated with `w ≤ z / 8 + 1.75 M²` and `M² ≤ .13 z`. Here `ρ = √s`. -/
theorem first_chi_ge {s B t ρ : ℝ} (hs : 0.759 < s) (hs1 : s + B ≤ 1) (hB : 0 ≤ B) (ht : 0 < t)
    (hBt : B < 0.13 * t) (hgap : 8 * (1 - B - s) ≤ t + 6 * B) (ht1 : t < 4 / 3)
    (hρ : 0 < ρ) (hρs : ρ ^ 2 = s) :
    0.99 + 5.6 * (B / s) ≤ (13.625 * s + 67.8125 * B) / ((13.75 - 5 * t) * ρ) := by
  have hs0 : 0 < s := by linarith
  have hD : 0 < 13.75 - 5 * t := by linarith
  have hρ1 : ρ ≤ 1 := by nlinarith
  -- `ρ ≤ (1 + s) / 2`
  have h1 : ρ ≤ (1 + s) / 2 := by nlinarith [sq_nonneg (ρ - 1)]
  rw [le_div_iff₀ (mul_pos hD hρ)]
  have h2 : (0.99 + 5.6 * (B / s)) * ((13.75 - 5 * t) * ρ) * s
      = (0.99 * s + 5.6 * B) * (13.75 - 5 * t) * ρ := by field_simp
  refine le_of_mul_le_mul_right ?_ hs0
  rw [h2]
  have h3 : 0 ≤ (0.99 * s + 5.6 * B) * (13.75 - 5 * t) := by positivity
  refine (mul_le_mul_of_nonneg_left h1 h3).trans ?_
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - s := ⟨_, rfl⟩
  obtain rfl : s = 1 - a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a ≤ 1.75 * B + t / 8 := by linarith
  have ha2 : a ≤ 0.241 := by linarith
  have ha3 : a ≤ 0.3525 * t := by linarith
  have hta := mul_nonneg ht.le (sub_nonneg.mpr ha2)
  have b1 : 3.501 * t - 11.933 * B ≤ 0.0125 - 6.81875 * a + 4.95 * t - 2.475 * (t * a) := by
    linarith
  have b2 : -9.1875 * B ≤ B * (-9.1875 - 29.3125 * a + 28 * t - 14 * (t * a)) := by
    have h4 : 0 ≤ -29.3125 * a + 28 * t - 14 * (t * a) := by linarith
    nlinarith [mul_nonneg hB h4]
  have b3 : 0.759 * (3.501 * t - 11.933 * B)
      ≤ (1 - a) * (0.0125 - 6.81875 * a + 4.95 * t - 2.475 * (t * a)) :=
    mul_le_mul (by linarith) b1 (by linarith) (by linarith)
  have e : (13.625 * (1 - a) + 67.8125 * B) * (1 - a)
      - (0.99 * (1 - a) + 5.6 * B) * (13.75 - 5 * t) * ((1 + (1 - a)) / 2)
      = (1 - a) * (0.0125 - 6.81875 * a + 4.95 * t - 2.475 * (t * a))
        + B * (-9.1875 - 29.3125 * a + 28 * t - 14 * (t * a)) := by ring
  linarith

/-- The square of the terms that are linear in `f` and `∇f`. -/
theorem mixed_sq_le {P f g G X : ℝ} (hG : 0 ≤ G) (hX1 : X ≤ 2.6) (hg : g ^ 2 ≤ 0.25 * X * G) :
    (P * f - 2 * g) ^ 2 ≤ (P ^ 2 + 2.6) * (f ^ 2 + G) := by
  have hXG : X * G ≤ 2.6 * G := mul_le_mul_of_nonneg_right hX1 hG
  have hg1 : 4 * g ^ 2 ≤ 2.6 * G := by linarith
  have hA : 0 ≤ P ^ 2 * G := by positivity
  have h2 : (4 * P * f * g) ^ 2 ≤ (P ^ 2 * G + 2.6 * f ^ 2) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ 4 * (P * f) ^ 2)
    nlinarith [sq_nonneg (P ^ 2 * G - 2.6 * f ^ 2)]
  have h4 := (neg_abs_le (4 * P * f * g)).trans' (neg_le_neg
    (abs_le_of_sq_le_sq h2 (by positivity)))
  nlinarith

/-- The quadratic in `χ₀ ≥ .99 + 5.6 M²` stays nonnegative (`main.tex` lines 1328–1335). -/
theorem chi_quadratic_nonneg {χ₀ M K : ℝ} (hK : 17.669 ≤ K) (hM1 : M ≤ 0.3421)
    (hχ : 0.99 + 5.6 * M ^ 2 ≤ χ₀) :
    0 ≤ K * χ₀ ^ 2 - (9 / 1.1 - 1) * 1.75 - M * (34.4 * χ₀ + 16.8) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = χ₀ - (0.99 + 5.6 * M ^ 2) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have h7 : χ₀ = 0.99 + 5.6 * M ^ 2 + δ := by linarith
  have h8 : 17.669 * χ₀ ^ 2 ≤ K * χ₀ ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  have h9 : 0 ≤ δ * (34 - 34.4 * M) := mul_nonneg hδ0 (by linarith)
  have h10 : 0 ≤ 17.669 * (0.99 + 5.6 * M ^ 2) ^ 2 - (9 / 1.1 - 1) * 1.75
      - M * (34.4 * (0.99 + 5.6 * M ^ 2) + 16.8) := by
    nlinarith [sq_nonneg (M ^ 2 - 0.174 * M), sq_nonneg (M - 0.142)]
  have h11 : 0 ≤ δ * M ^ 2 := by positivity
  have h12 : 0 ≤ δ ^ 2 := sq_nonneg _
  rw [h7] at h8 ⊢
  nlinarith

/-- The scalar bound for one omitted column in the test with eight columns, with
`f² + G = |∇(V · ū)|²`-mass at most `2.16 M²` (`main.tex` lines 1312–1331): `K` is
`14 b' - h - 36 / (h + r')` for `λ = 1.1`, and `σ = 1 / √s`. -/
theorem first_column_scalar {χ₀ f G g m X σ K : ℝ} (hK : 17.669 ≤ K) (hK1 : K ≤ 17.67) (hm : 0 ≤ m)
    (hm1 : m < 0.117) (hχ : 0.99 + 5.6 * m ≤ χ₀) (hG : 0 ≤ G) (hfG : f ^ 2 + G ≤ 2.16 * m)
    (hX1 : X ≤ 2.6) (hg : g ^ 2 ≤ 0.25 * X * G) (hσ : 0 ≤ σ) (hσ1 : σ ^ 2 ≤ 1.3176) :
    0 ≤ K * (χ₀ + f) ^ 2 - 0.9 * G - 32 / 21 * 1.9 * (f ^ 2 + G) - 12 * (χ₀ + f) * f - 2 * g
      - (9 / 1.1 - 1) * 1.75 + 12.5 * (0.775 * f * σ) + 6.25 * 1.55 ^ 2 * m := by
  have hσ2 : σ ≤ 1.148 := by nlinarith
  have hχ0 : 0.99 ≤ χ₀ := by linarith
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ M ^ 2 = m := ⟨√m, Real.sqrt_nonneg _, Real.sq_sqrt hm⟩
  have hM1 : M ≤ 0.3421 := by nlinarith
  obtain ⟨P, hP⟩ : ∃ P, P = (2 * K - 12) * χ₀ + 9.6875 * σ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    have h : 0 ≤ 2 * K - 12 := by linarith
    rw [hP]; positivity
  -- the mixed terms
  have h1 : (P * f - 2 * g) ^ 2 ≤ (P ^ 2 + 2.6) * (f ^ 2 + G) := by
    exact mixed_sq_le hG hX1 hg
  have h2 : P ≤ 23.34 * χ₀ + 11.1213 := by
    rw [hP]
    have h := mul_le_mul_of_nonneg_right (by linarith : 2 * K - 12 ≤ 23.34)
      (by linarith : (0 : ℝ) ≤ χ₀)
    linarith
  have h3 : (P * f - 2 * g) ^ 2 ≤ (M * (34.4 * χ₀ + 16.8)) ^ 2 := by
    have h4 : P ^ 2 ≤ (23.34 * χ₀ + 11.1213) ^ 2 := pow_le_pow_left₀ hP0 h2 2
    have h5 : (P ^ 2 + 2.6) * (f ^ 2 + G) ≤ ((23.34 * χ₀ + 11.1213) ^ 2 + 2.6) * (2.16 * m) :=
      mul_le_mul (by linarith) hfG (by positivity) (by positivity)
    have h6 : ((23.34 * χ₀ + 11.1213) ^ 2 + 2.6) * 2.16 ≤ (34.4 * χ₀ + 16.8) ^ 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 hm
    rw [mul_pow, hM]
    linarith
  have h4 := neg_abs_le (P * f - 2 * g)
  have h5 := abs_le_of_sq_le_sq h3 (by positivity)
  -- the bound in `χ₀`
  have h6 : 0 ≤ K * χ₀ ^ 2 - (9 / 1.1 - 1) * 1.75 - M * (34.4 * χ₀ + 16.8) := by
    exact chi_quadratic_nonneg hK hM1 (by rw [hM]; exact hχ)
  have h7 : K * (χ₀ + f) ^ 2 - 0.9 * G - 32 / 21 * 1.9 * (f ^ 2 + G) - 12 * (χ₀ + f) * f - 2 * g
      - (9 / 1.1 - 1) * 1.75 + 12.5 * (0.775 * f * σ) + 6.25 * 1.55 ^ 2 * m
      = (K * χ₀ ^ 2 - (9 / 1.1 - 1) * 1.75) + (P * f - 2 * g) + (K - 12) * f ^ 2
        + (6.25 * 1.55 ^ 2 * m - 0.9 * G - 32 / 21 * 1.9 * (f ^ 2 + G)) := by rw [hP]; ring
  have h8 : 0 ≤ (K - 12) * f ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h9 : 0 ≤ 6.25 * 1.55 ^ 2 * m - 0.9 * G - 32 / 21 * 1.9 * (f ^ 2 + G) := by
    have := sq_nonneg f
    linarith
  rw [h7]
  linarith

end HarmonicMap
