module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collecting the two stress comparisons

III.1.16, `main.tex` lines 8204–8222, 8264–8284 and 8383–8464.
The stress moment changes the coefficient of the angular defect. The
height term retains its original spread coefficient throughout.
-/

public section

namespace HarmonicMap

/-- Collect the scalar contributions before substituting the two rows.
The term with the degree-zero pair cancels against the adjusted mean. -/
theorem self_stress_scalar
    {t s main H re q E odd ro G G₀ δ a P Pₑ Y Y' h₀ I MR F S R m U qc b T A B r
      K MZ ZA ZP W O Z L R₀ β τ σ vC rc q₀ u₀ ZQ ZE ZU c' cD cP N₀ N θ X : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (hB : B = t * E) (hr : r = ro - 24 * E - 10 * q + re) (hO : O = t * Z)
    (hG : G₀ = G + 7 * β * τ)
    (hmix : s * Y + t * (7 * β * τ * (1 - δ) - (L + ZQ * q + ZE * E + ZU * U)) ≤
      β * (ZA + MZ / s))
    (hwedge : s * Y' + β * (31.25 * a ^ 2 * Pₑ / s) +
        c' * (2 * N₀ + t * (4 / 11 * (1 - θ) * q - (X - 1) * U + 2 * N))
        - cP * (t * (E + q + U)) - cD * W ≤
      β * (31.25 * a ^ 2 * P / s + 26.25 * ZP) + O)
    (hgc : main + H * (re - 10 * q - 24 * E) + odd * ro + G₀ * δ +
      β * ((a ^ 2 * (31.25 * P + 0.8 * K) + h₀ * I) / (s * t) +
        (MR / (s * t) + F / (7 * 61.5 * t) + MZ / (s * t) + (ZA + 26.25 * ZP) / t)) +
      S ≤ R - Z)
    (ha : (m - σ) * B - t * (vC * (q + U) + (rc * R₀ + q₀ * q + u₀ * U))
        + qc * (t * q) - b * (t * U) + t * T + t * A + H * (t * ro)
      ≤ G * (t * δ) + H * (t * r) + t * S + β * a ^ 2 * ((31.25 * Pₑ + 0.8 * K) / s)
        + 18 * β * h₀ * (I / (18 * s)) + β * (MR / s)
        + β * (F / (7 * 61.5)) - cD * W + 2 * c' * N₀) :
    main + odd * ro + ((m - (σ + ZE + cP)) * E - rc * R₀ +
      (qc + c' * (4 / 11) * (1 - θ) - (vC + q₀ + ZQ + cP)) * q -
      (b + (vC + u₀ + ZU + cP + c' * (X - 1))) * U + T + (A + 2 * c' * N))
      + (Y + Y') / (t / s) + 7 * β * τ - L ≤ R := by
  have hw : β * a ^ 2 * ((31.25 * Pₑ + 0.8 * K) / s) + 18 * β * h₀ * (I / (18 * s))
      + β * (MR / s) + β * (F / (7 * 61.5)) - β * (31.25 * a ^ 2 * Pₑ / s)
      + β * (31.25 * a ^ 2 * P / s + 26.25 * ZP) + β * (ZA + MZ / s) =
      t * (β * ((a ^ 2 * (31.25 * P + 0.8 * K) + h₀ * I) / (s * t) +
        (MR / (s * t) + F / (7 * 61.5 * t) + MZ / (s * t) + (ZA + 26.25 * ZP) / t))) := by
    field_simp
    ring
  have hY : t * ((Y + Y') / (t / s)) = s * (Y + Y') := by field_simp
  rw [hB, hr] at ha
  rw [hG] at hgc
  rw [hO] at hwedge
  apply le_of_mul_le_mul_left _ ht
  norm_num at hw hgc ha hmix hwedge ⊢
  linear_combination t * hgc + ha + hw + hmix + hwedge + hY

end HarmonicMap
