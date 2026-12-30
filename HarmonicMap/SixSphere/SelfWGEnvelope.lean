module

public import HarmonicMap.Defs.SelfWGThirteen
public import HarmonicMap.SixSphere.SelfWGParity
public import HarmonicMap.SixSphere.SelfWGMean
public import HarmonicMap.SixSphere.SelfWGCost
import Mathlib.Tactic.Linarith

/-!
# Fitting the two mean costs into the first-mode reserve

III.4G.1–3 of `main.tex`. The signed pairing U has already been charged to the
strong first harmonic and to the two families of weak coefficients.
-/

public section

namespace HarmonicMap

/-- Combine both rows of (WH13) with the two weak means and the common mixed term. -/
theorem self_wg_envelope (x r R l p P s j J g L t τ υ E O e f U D : ℝ)
    (hx : x ≤ 1) (hr : 0 ≤ R) (hL : 0 ≤ L) (hg : 0 ≤ g)
    (hP : 0 ≤ P) (hs : 0 ≤ s) (hsg : s ≤ 0.60 * g) (hsp : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ 7090 * s) (ht : g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L) ≤ t)
    (hτ : 0 < τ) (hυ : 0 < υ) (hτυ : 1 ≤ τ * υ) :
    let W := 15.375 - 10 / (1 + 5.5 * P)
    let a := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let H := 3.55 * g + 8.88 * (0.05 + 0.19 * p ^ 2 + 0.08 * (R + L))
    let A := 22.875 + (selfWHOnePhi (1 - x) - 28.65) + 3.65 * s - selfWDHO x s
    let B := 40.225 + 6 * s - selfWDHE x
    8.62 * r * p + selfWHTenD false x R l + τ * selfWHTenK x R l +
      selfWGFirst x R l s j τ + J ^ 2 / (24 * (W + 10 * s)) ≤ A →
    8.62 * r * p + selfWHTenD true x R l + υ * selfWHTenK x R l +
      selfWGFirst x R l s j υ + J ^ 2 / (864 * s) ≤ B →
    U ≤ D + (selfWGFirst x R l s j τ * E ^ 2 + selfWGFirst x R l s j υ * O ^ 2 +
      H * (E ^ 2 + O ^ 2)) →
    8.62 * r * p * (E ^ 2 + O ^ 2) +
      (selfWHTenD false x R l * E ^ 2 + selfWHTenD true x R l * O ^ 2 +
        2 * selfWHTenK x R l * E * O) +
      (J / Real.sqrt 6 * e * E + J / Real.sqrt 6 * f * O) + U ≤
    (A + 5.23 * s + 8.88 * (a - s)) * E ^ 2 + (B + 12 * t - 14 * s) * O ^ 2 +
      ((W + 6 * s) * e ^ 2 + 36 * s * f ^ 2) + D := by
  intro W a H A B hA hB hU
  have hk : 0 ≤ selfWHTenK x R l := by
    unfold selfWHTenK
    exact mul_nonneg (by linarith only [hx]) (Real.sqrt_nonneg _)
  have h₁ := self_wg_mean P s J e E hP hs hsp hJ
  have h₂ := self_wg_remainder s J f O hs hJ
  have h₃ := mul_le_mul_of_nonneg_left (self_wg_split τ υ E O hτ hυ hτυ) hk
  obtain ⟨h₄, h₅⟩ := self_wg_reserve p g R L s t hg hr hL hsg ht
  change H ≤ 8.88 * (a - s) at h₄
  change H ≤ 12 * t - 14 * s at h₅
  change J / Real.sqrt 6 * e * E ≤ (W + 6 * s) * e ^ 2 +
    (J ^ 2 / (24 * (W + 10 * s)) + 5.23 * s) * E ^ 2 at h₁
  linarith only [h₁, h₂, h₃, hU, mul_le_mul_of_nonneg_right h₄ (sq_nonneg E),
    mul_le_mul_of_nonneg_right h₅ (sq_nonneg O), mul_le_mul_of_nonneg_right hA (sq_nonneg E),
    mul_le_mul_of_nonneg_right hB (sq_nonneg O)]

end HarmonicMap
