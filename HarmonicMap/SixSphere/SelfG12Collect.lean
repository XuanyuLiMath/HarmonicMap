module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Collecting the localized comparison

III.1.20, `main.tex` lines 9038–9149. Work in units of the energy
excess. The signed six-axis stress sum cancels before the gain is
divided by z. The rotation and centered mean costs cancel separately.
-/

open scoped Real

public section

namespace HarmonicMap

/-- Combine the signed variation with the mean, projection and exterior estimates.
The variable `Y` is the six-axis series with the mean term removed. -/
theorem self_g_twelve_collect
    {t s main H re q E ro G G₀ δ a P Pₑ h₀ I MR F S m U qc b T A B r
      K MZ ZA ZP W R₀ N₀ N θ X ρ Z v ℓ Q₀ V₀ V Y₀ Y : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (hB : B = t * E) (hr : r = ro - 24 * E - 10 * q + re)
    (hG : G₀ = G) (hY : Y₀ = -(135 / 11) * (Q₀ / t) + Y)
    (hdiag : s * (0.486 * v + 0.0538 * ℓ) -
      t * (0.0023 + 0.047 * q + 0.123 * E + 0.071 * √(E * q) + 0.091 * U) ≤
      s * (0.4 * (13 / 11 * v) - 0.014 * v + 0.013 * ℓ) + 0.4 * ZA + 0.8 * ρ * Z)
    (hmz : t * (-0.446 * √(E * (q + U))) ≤ 0.4 * MZ / s)
    (hwedge : 0.4 * (31.25 * a ^ 2 * Pₑ / s) +
        0.092169 * (2 * N₀ + t * (4 / 11 * (1 - θ) * q - (X - 1) * U + 2 * N))
        - 0.093 * (t * (E + q + U)) - 0.081 * W ≤
      0.4 * (31.25 * a ^ 2 * P / s + 26.25 * ZP))
    (hgc : main + H * (re - 10 * q - 24 * E) + (H - 0.5166) * ro + G₀ * δ +
      0.4 * ((a ^ 2 * (31.25 * P + 0.8 * K) + h₀ * I) / (s * t) +
        (MR / (s * t) + F / (7 * 61.5 * t) + MZ / (s * t) + (ZA + 26.25 * ZP) / t)) +
      S + 0.4 * Y₀ + 0.4 * (13 / 11 * (v / (t / s))) +
      (-0.014 * v + 0.013 * ℓ) / (t / s) ≤ 0.66 + -(2 * 0.4 * ρ) / t * Z +
        (1.353 * (7 * V₀ / (9 * t) + V) + 0.104 * v + 0.055 * E))
    (ha : (m - 7) * B - t * (0.29 * (q + U) + (0.0035 * R₀ + 0.115 * q + 0.335 * U))
        + qc * (t * q) - b * (t * U) + t * T + t * A + H * (t * ro)
        + ((135 * 0.4 / 11) * Q₀ + 1.353 * (7 / 9) * V₀ +
          t * (0.446 * √(E * (q + U)) + 0.071 * √(E * q)))
      ≤ G * (t * δ) + H * (t * r) + t * S + 0.4 * a ^ 2 * ((31.25 * Pₑ + 0.8 * K) / s)
        + 18 * 0.4 * h₀ * (I / (18 * s)) + 0.4 * (MR / s)
        + 0.4 * (F / (7 * 61.5)) - 0.081 * W + 2 * 0.092169 * N₀) :
    main + (H - 0.5166) * ro + ((m - 7.271) * E - 0.0035 * R₀ +
      (qc + 0.092169 * (4 / 11) * (1 - θ) - 0.545) * q -
      (b + (0.809 + 0.092169 * (X - 1))) * U + T + (A + 2 * 0.092169 * N)) +
      0.4 * Y - 1.353 * V + (0.486 * v + 0.0538 * ℓ) / (t / s) - 0.104 * v - 0.0023 ≤
      0.66 := by
  rw [hB, hr] at ha
  rw [hG, hY] at hgc
  apply le_of_mul_le_mul_left _ ht
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl))
    t * hgc + ha + hdiag + hmz + hwedge

end HarmonicMap
