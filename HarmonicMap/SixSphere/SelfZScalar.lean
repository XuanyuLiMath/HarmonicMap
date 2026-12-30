module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collecting the gains in the diagonal comparison

III.1.13, `main.tex` lines 7752–7805. The angular contraction cancels
between the two bounds. The harmonic costs total .75 in degree two and
1.31 in higher even degrees.
-/

public section

namespace HarmonicMap

/-- Combine the diagonal gain with the original even contribution before
dividing by the excess energy. -/
theorem self_z_scalar
    {t s main H re q E odd ro G δ a P Pₑ Y h₀ I MR F S R m U qc b T A B r
      K MZ ZA ZP W O Z N R₀ : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (hB : B = t * E) (hr : r = ro - 24 * E - 10 * q + re) (hO : O = t * Z)
    (hgain : s * Y + t * (N - 0.427 * q - 0.877 * U - 3.766 * E) +
        0.4 * (31.25 * a ^ 2 * Pₑ / s) - 1.065 * W ≤
      0.4 * (31.25 * a ^ 2 * P / s + MZ / s + ZA + 26.25 * ZP) + O)
    (hgc : main + H * (re - 10 * q - 24 * E) + odd * ro + G * δ +
      0.4 * ((a ^ 2 * (31.25 * P + 0.8 * K) + h₀ * I) / (s * t) +
        (MR / (s * t) + F / (7 * 61.5 * t) + MZ / (s * t) + (ZA + 26.25 * ZP) / t)) +
      S ≤ R - Z)
    (ha : (m - 3.36) * B - t * (0.193 * (q + U) + (0.005 * R₀ + 0.13 * q + 0.24 * U))
        + qc * (t * q) - b * (t * U) + t * T + t * A + H * (t * ro)
      ≤ G * (t * δ) + H * (t * r) + t * S + 0.4 * a ^ 2 * ((31.25 * Pₑ + 0.8 * K) / s)
        + 18 * 0.4 * h₀ * (I / (18 * s)) + 0.4 * (MR / s)
        + 0.4 * (F / (7 * 61.5)) - 1.065 * W) :
    main + odd * ro + ((m - 7.126) * E - 0.005 * R₀ +
      (qc - 0.75) * q - (b + 1.31) * U + T + A) + Y / (t / s) + N ≤ R := by
  have hw : 0.4 * a ^ 2 * ((31.25 * Pₑ + 0.8 * K) / s) + 18 * 0.4 * h₀ * (I / (18 * s))
      + 0.4 * (MR / s) + 0.4 * (F / (7 * 61.5)) - 0.4 * (31.25 * a ^ 2 * Pₑ / s)
      + 0.4 * (31.25 * a ^ 2 * P / s + MZ / s + ZA + 26.25 * ZP) =
      t * (0.4 * ((a ^ 2 * (31.25 * P + 0.8 * K) + h₀ * I) / (s * t) +
        (MR / (s * t) + F / (7 * 61.5 * t) + MZ / (s * t) + (ZA + 26.25 * ZP) / t))) := by
    field_simp
    ring
  have hY : t * (Y / (t / s)) = s * Y := by field_simp
  rw [hB, hr] at ha
  rw [hO] at hgain
  apply le_of_mul_le_mul_left _ ht
  norm_num at hw hgc ha hgain ⊢
  linear_combination t * hgc + ha + hw + hgain + hY

end HarmonicMap
