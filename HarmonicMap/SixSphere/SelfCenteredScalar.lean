module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collecting the gains in the diagonal comparison

III.1.14, `main.tex` lines 7983–8036. The angular contraction cancels
between the two bounds. The harmonic costs total .782 + .116 θ in degree
two and 2.26 in higher even degrees.
-/

public section

namespace HarmonicMap

/-- Combine the diagonal gain with the original even contribution before
dividing by the excess energy. -/
theorem self_centered_scalar
    {t s main H re q E odd ro G δ a P Pₑ Y h₀ I MR F S R m U qc b T A B r
      K MZ ZA ZP W O Z N θ R₀ : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (hB : B = t * E) (hr : r = ro - 24 * E - 10 * q + re) (hO : O = t * Z)
    (hgain : s * Y - t * (N + (0.461 + 0.116 * θ) * q + 4.03 * E + 1.859 * U) +
        0.4 * (31.25 * a ^ 2 * Pₑ / s) - 0.924 * W ≤
      0.4 * (31.25 * a ^ 2 * P / s + MZ / s + ZA + 26.25 * ZP) + O)
    (hgc : main + H * (re - 10 * q - 24 * E) + odd * ro + G * δ +
      0.4 * ((a ^ 2 * (31.25 * P + 0.8 * K) + h₀ * I) / (s * t) +
        (MR / (s * t) + F / (7 * 61.5 * t) + MZ / (s * t) + (ZA + 26.25 * ZP) / t)) +
      S ≤ R - Z)
    (ha : (m - 3.22) * B - t * (0.201 * (q + U) + (0.0054 * R₀ + 0.12 * q + 0.20 * U))
        + qc * (t * q) - b * (t * U) + t * T + t * A + H * (t * ro)
      ≤ G * (t * δ) + H * (t * r) + t * S + 0.4 * a ^ 2 * ((31.25 * Pₑ + 0.8 * K) / s)
        + 18 * 0.4 * h₀ * (I / (18 * s)) + 0.4 * (MR / s)
        + 0.4 * (F / (7 * 61.5)) - 0.924 * W) :
    main + odd * ro + ((m - 7.25) * E - 0.0054 * R₀ +
      (qc - (0.782 + 0.116 * θ)) * q - (b + 2.26) * U + T + A) + Y / (t / s) - N ≤ R := by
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
