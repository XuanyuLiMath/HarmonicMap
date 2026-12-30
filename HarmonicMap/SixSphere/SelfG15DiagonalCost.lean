module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Scalar costs of the localized diagonal trial

III.1.23, `main.tex` lines 9583–9600. Keep the seventh axis in the
linear gain. Its positive part at the reference value 1/18 pays for
the seventh contribution to the quadratic moment.
-/

open scoped Real

public section

namespace HarmonicMap

private theorem g_fifteen_gain {ℓ v T : ℝ} (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv : 0 ≤ v) (hT : T ≤ 0.00259 * v + 0.0049 * ℓ) :
    let τ := 3 * 0.30 / (110 * 0.4 * (2.25 * 0.43 * (251 / 171 : ℝ)))
    0.4226 * v + 0.0772 * ℓ ≤
      0.30 * (13 / 11 * v) + 0.044 * v + 0.0185 * ℓ + 2.28 * τ * v +
      1.137 * (1 - ℓ) * (0.07 * ℓ) - 2.478 * T -
      1.581 * (7 * τ ^ 2 * v + 0.0049 * ℓ ^ 2) := by
  intro τ
  unfold τ
  linarith only [hv, hl, hT, mul_le_mul_of_nonneg_right hl' hl]

private theorem g_fifteen_reference {s t e q : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.44)
    (he : 0 ≤ e) (hq : 0 ≤ q)
    (hx : 1 - s ≤ t * (1 / 18 + 5 * q / 9 + 4 * e / 3)) :
    let k : ℝ := 251 / 171
    let R := 13.5 * (1 + k) / 7
    let ρ := 2.25 * 0.43 * k
    let d₀ := 13.5 * s / (13.5 - 4 * t)
    0.34 * t - 4.39 * (t * (5 * q / 9 + 4 * e / 3)) ≤
      0.8 * (R * (d₀ - 1) - ρ * t / 2) := by
  intro k R ρ d₀
  have h : 0 < 13.5 - 4 * t := by linarith only [ht']
  have hh : 0 ≤ t * (5 * q / 9 + 4 * e / 3) := by positivity
  have hd : (13.5 - 4 * t) * d₀ = 13.5 * s := mul_div_cancel₀ _ h.ne'
  apply (mul_le_mul_iff_right₀ h).mp
  unfold R ρ k
  linarith only [hd, hx, ht, sq_nonneg t, hh, mul_le_mul_of_nonneg_right ht' hh]

private theorem g_fifteen_remainder {s t ℓ v T e q : ℝ} (ht : 0 ≤ t)
    (he : 0 ≤ e) (hq : 0 ≤ q) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv' : v ≤ 0.059) (hT : T ≤ 0.00259 * v + 0.0049 * ℓ) (hT₀ : 0 ≤ T)
    (hT' : T ≤ 0.000643) (hx : 1 - s ≤ t * (1 / 18 + 5 * q / 9 + 4 * e / 3)) :
    let S := 0.07 * ℓ
    0.028 * (1 - s) + 4.39 * (t * (5 * q / 9 + 4 * e / 3)) * S +
      (4.48 * (1 - s) + 0.970 * t + 0.643 * t * (4 * (1 + 6 * e) / 9 + 31 * q / 9)) * T ≤
      0.34 * t * S + t * (0.0023 + 0.040 * q + 0.092 * e) := by
  intro S
  have hS : S ≤ 0.007 := by unfold S; linarith only [hl']
  have h₀ := mul_le_mul_of_nonneg_left hS (show 0 ≤ t * (5 * q / 9 + 4 * e / 3) by positivity)
  have h₁ : T ≤ 0.00259 * 0.059 + 0.0049 * ℓ := by linarith only [hT, hv']
  unfold S at *
  linarith only [hx, mul_le_mul_of_nonneg_right hx hT₀, h₀,
    mul_le_mul_of_nonneg_left h₁ ht, mul_le_mul_of_nonneg_left hT' (mul_nonneg ht he),
    mul_le_mul_of_nonneg_left hT' (mul_nonneg ht hq), ht, mul_nonneg ht hl,
    mul_nonneg ht he, mul_nonneg ht hq]

/-- The cost in (ZA) after cancellation of the first six linear derivative terms. -/
theorem self_g_fifteen_diagonal_cost {s t ℓ v T e q U : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 0.44)
    (he : 0 ≤ e) (hq : 0 ≤ q) (hU : 0 ≤ U) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (hT : T ≤ 0.00259 * v + 0.0049 * ℓ) (hT₀ : 0 ≤ T)
    (hT' : T ≤ 0.000643) (hx : 1 - s ≤ t * (1 / 18 + 5 * q / 9 + 4 * e / 3)) :
    let k : ℝ := 251 / 171
    let ρ := 2.25 * 0.43 * k
    let H := 2.25 * k ^ 2
    let δ := 4.5 * k - 5
    let τ := 3 * 0.30 / (110 * 0.4 * ρ)
    let R := 13.5 * (1 + k) / 7
    let d₀ := 13.5 * s / (13.5 - 4 * t)
    let S := 0.07 * ℓ
    let X := -(7 * τ * v) + 0.07 * ℓ ^ 2
    let Y := 7 * τ ^ 2 * v + 0.0049 * ℓ ^ 2
    let E := 20 / 7 * e + 6.60 * √(e * q) + 0.63 * q + 8.4 * U
    let A := 1 / 7 + t / 2 + t * E
    let B := 5.5 + 5 * (1 - s) + H * A + δ * t * (4 * (1 + 6 * e) / 9 + 31 * q / 9)
    let C := (5 + 5 * H - δ) * s / 7
    s * (0.4226 * v + 0.0772 * ℓ) -
      t * (0.0023 + 0.047 * q + 0.123 * e + 0.062 * √(e * q) + 0.091 * U) ≤
      s * (0.30 * (13 / 11 * v) + 0.044 * v + 0.0185 * ℓ) +
      0.8 * R * d₀ * S - (0.8 * (0.57 * 5.5 * S + ρ * S * (A + 5 * (s * ℓ) / 7)) +
        2.28 * (s / 7 * X) + 0.028 * (1 - s)) - 0.4 * (B * T + C * Y) +
      0.4 * (R ^ 2 * s * S ^ 2 / (13.5 - 4 * t) - δ * (s * S ^ 2 / 7)) := by
  intro k ρ H δ τ R d₀ S X Y E A B C
  have hS : 0 ≤ S := by unfold S; positivity
  have hS' : S ≤ 0.007 := by unfold S; linarith only [hl']
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hsq : 0 ≤ R ^ 2 * s * S ^ 2 / (13.5 - 4 * t) - δ * (s * S ^ 2 / 7) := by
    rw [sub_nonneg, le_div_iff₀ (by linarith only [ht'] : 0 < 13.5 - 4 * t)]
    unfold R δ k
    linarith only [mul_nonneg hs (sq_nonneg S), mul_nonneg (mul_nonneg hs (sq_nonneg S)) ht]
  have hco : 0.8 * ρ * S + 0.4 * H * T ≤ 0.00921 := by
    unfold ρ H k
    linarith only [hS', hT']
  have hax : (0.8 * ρ * S + 0.4 * H * T) * (t * E) ≤
      t * (0.031 * e + 0.062 * √(e * q) + 0.007 * q + 0.091 * U) := by
    refine (mul_le_mul_of_nonneg_right hco (mul_nonneg ht hE)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ht
    unfold E
    linarith only [he, hq, hU, Real.sqrt_nonneg (e * q)]
  have hB : 0.4 * (B * T + C * Y) ≤
      s * (2.478 * T + 1.581 * Y) + 0.4 * H * T * (t * E) +
      (4.48 * (1 - s) + 0.970 * t + 0.643 * t * (4 * (1 + 6 * e) / 9 + 31 * q / 9)) * T := by
    unfold B C A H δ k
    linarith only [mul_nonneg hs hT₀, mul_nonneg (sub_nonneg.mpr hs') hT₀, mul_nonneg ht hT₀,
      mul_nonneg hs hY, mul_nonneg (mul_nonneg ht he) hT₀, mul_nonneg (mul_nonneg ht hq) hT₀]
  have hmain := mul_le_mul_of_nonneg_left (g_fifteen_gain hl hl' hv hT) hs
  have hbase := mul_le_mul_of_nonneg_right (g_fifteen_reference ht ht' he hq hx) hS
  have hrem := g_fifteen_remainder ht he hq hl hl' hv' hT hT₀ hT' hx
  have h₁ := mul_nonneg (sub_nonneg.mpr hs') hS
  have h₂ := mul_nonneg (mul_nonneg hs (show 0 ≤ 1 - ℓ by linarith only [hl'])) hS
  dsimp only at hmain hbase hrem
  unfold S at h₁ h₂ hbase hsq hax
  unfold R δ k at hsq
  unfold H ρ k at hax
  unfold B C A Y τ H ρ δ k at hB
  unfold X B C A Y τ H ρ δ R d₀ S k
  linarith only [hmain, hbase, hrem, hsq, hax, hB, h₁, h₂]

end HarmonicMap
