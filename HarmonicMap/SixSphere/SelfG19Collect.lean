module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Collecting the uncompleted mean estimate

III.1.27, `main.tex` lines 10253–10307. Retain the ratio in the
rotation charge and the sharpened reserve before normalizing.
-/

open scoped Real

public section

namespace HarmonicMap

/-- Combine the signed variation with the mean, projection and exterior estimates.
The variable `Y` is the six-axis series with the mean term removed. -/
theorem self_g_nineteen_collect
    {t s main H re q E ro G G₀ δ a P Pₑ h₀ I MR F S m U qc b T A B r
      K MZ ZA ZP W Z₀ R₀ N₀ N θ X ρ Z v ℓ Q₀ V₀ V Y₀ Y : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (hB : B = t * E) (hr : r = ro - 24 * E - 10 * q + re)
    (hG : G₀ = G) (hY : Y₀ = -(135 / 11) * (Q₀ / t) + Y)
    (hdiag : s * (0.4226 * v + 0.0772 * ℓ) -
      t * (0.0023 + 0.047 * q + 0.123 * E + 0.062 * √(E * q) + 0.091 * U) ≤
      s * (0.30 * (13 / 11 * v) + 0.044 * v + 0.0185 * ℓ) + 0.4 * ZA + 0.8 * ρ * Z)
    (hmz : t * (-0.451 * √(E * (q + U))) ≤ 0.4 * MZ / s)
    (hwedge : 0.4 * (31.25 * a ^ 2 * Pₑ / s) +
        0.061047 * (2 * N₀ + t * (4 / 11 * (1 - θ) * q - (X - 1) * U + 2 * N))
        - 0.062 * (t * (E + q + U)) - 0.164 * W ≤
      0.4 * (31.25 * a ^ 2 * P / s + 26.25 * ZP))
    (hgc : main + H * (re - 10 * q - 24 * E) + (H - 0.5166) * ro + G₀ * δ +
      0.4 * ((a ^ 2 * (31.25 * P + 0.8 * K) + h₀ * I) / (s * t) +
        (MR / (s * t) + F / (7 * 61.5 * t) + MZ / (s * t) + (ZA + 26.25 * ZP) / t)) +
      S + 0.30 * Y₀ + 0.30 * (13 / 11 * (v / (t / s))) +
      ((0.0515 + 0.43 * (1 - 2.51 * v - 0.8518)) * v + 0.0185 * ℓ) / (t / s) ≤
      0.66 + -(2 * 0.4 * ρ) / t * Z +
        (0.893 * (7 * V₀ / (9 * t) + V) +
          0.0675 * (1 - 2.51 * v) * v + 0.032 * E))
    (ha : m * B - t * (2.35 * √(E * (q + U)) + (0.0177 * Z₀ * R₀ + 0.051 * q + 0.095 * U))
        + qc * (t * q) - b * (t * U) + t * T + t * A + H * (t * ro)
        + ((135 * 0.30 / 11) * Q₀ + 0.893 * (7 / 9) * V₀ +
          t * (0.451 * √(E * (q + U)) + 0.062 * √(E * q)))
      ≤ G * (t * δ) + H * (t * r) + t * S + 0.4 * a ^ 2 * ((31.25 * Pₑ + 0.8 * K) / s)
        + 18 * 0.4 * h₀ * (I / (18 * s)) + 0.4 * (MR / s)
        + 0.4 * (F / (7 * 61.5)) - 0.164 * W + 2 * 0.061047 * N₀) :
    main + (H - 0.5166) * ro + ((m - 0.217) * E - 0.0177 * Z₀ * R₀ -
      2.35 * √(E * (q + U)) +
      (qc + 0.061047 * (4 / 11) * (1 - θ) - 0.160) * q -
      (b + (0.248 + 0.061047 * (X - 1))) * U + T + (A + 2 * 0.061047 * N)) +
      0.30 * Y - 0.893 * V +
      ((0.4226 + 0.0075 + 0.43 * (1 - 2.51 * v - 0.8518)) * v + 0.0772 * ℓ) / (t / s) -
      0.0675 * (1 - 2.51 * v) * v - 0.0023 ≤
      0.66 := by
  rw [hB, hr] at ha
  rw [hG, hY] at hgc
  apply le_of_mul_le_mul_left _ ht
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl))
    t * hgc + ha + hdiag + hmz + hwedge

end HarmonicMap
