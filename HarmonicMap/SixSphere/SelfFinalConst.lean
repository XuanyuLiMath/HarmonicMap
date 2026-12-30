module

public import HarmonicMap.Defs.SelfFinal
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The constant coefficient

III.8.4 of `main.tex`: the bounds for `u`, and the comparison of the constant term behind (FS1) with
`K` in (8.10).
-/

public section

namespace HarmonicMap

/-- Both bounds for the shift `u` that are used in III.8.3 and III.8.4. -/
theorem self_final_u {p g L h : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 5 / 3)
    (hL : L ≤ 1) (hh : h ≤ 1.007 - 0.35 * p ^ 2 + 0.085 * L) :
    h + 0.494 * p ^ 2 * Real.sqrt g ≤
        1.007 + 0.085 * L - 0.1524 * p ^ 2 + 0.30875 * p ^ 2 * g ∧
      h + 0.494 * p ^ 2 * Real.sqrt g ≤ 1.3805 := by
  have hs : 0.494 * Real.sqrt g ≤ 0.1976 + 0.30875 * g := by
    linarith only [sq_nonneg (Real.sqrt g - 0.8), Real.sq_sqrt hg]
  have hr : Real.sqrt g ≤ 1.2911 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hg']
  have hy : p ^ 2 ≤ 1 := by nlinarith only [hp, hp']
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg p), hh]
  · linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg p), hh, hL, hy]

/-- The constant term. Here `l = L / 10`, `r = √(R L)`, `e` is the first cost in (8.9), and `k` is
the price of `l` in (FI26). -/
theorem self_final_k {p g R L m t u ℓ r e q c d k c₁ c₂ τ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hR : 0 ≤ R) (hR' : R ≤ 0.954) (hL : 0 ≤ L) (hL' : L ≤ 1)
    (hm : 0.202 * p ≤ 0.83 * m) (ht : selfPA p g R L ≤ t) (ht' : t ≤ τ * selfPA p g R L)
    (hu : u ≤ 1.007 + 0.085 * L - 0.1524 * p ^ 2 + 0.30875 * p ^ 2 * g)
    (hℓ : L / 10 ≤ ℓ) (hr : 2 * r ≤ R + L) (he : e ≤ 0.16 - 0.228 * q) (hq : 0 ≤ q)
    (hk : k ≤ 10 * d) (hc₂ : 0 ≤ c₂) :
    let A := selfPA p g R L
    let s := (6.85 / 52) ^ 2 * p ^ 2
    selfPK p g R L c d c₁ c₂ τ q ≤
      0.00882 - 0.0012 * p ^ 2 - 0.000413 * u +
        s * ((1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) + (4.71 - 3 * p - 0.544 * r) - u - e) +
        (1.276 - 8.58 * (L / 10) - 0.31 * R) * (L / 10) - A * (c + L / 10 * k) -
        0.0165 * t * (L / 10) +
        R * (c₁ * g + c₂ * (A * (1 + 0.83 * m) - g) + 0.039 * t * ℓ) := by
  intro A s
  have hA : 0 ≤ A := by unfold A selfPA; positivity
  have hy : p ^ 2 ≤ 1 := by nlinarith only [hp, hp']
  have hgy : g * p ^ 2 ≤ 5 / 3 := by nlinarith only [hg, hg', hy, sq_nonneg p]
  -- the factor of the squared spread
  let B := 7.763 - 4.88 * p - 0.468 * p ^ 2 - 0.272 * R - 0.357 * L + 0.228 * q -
    0.309 * g * p ^ 2
  have hB : 0 ≤ B := by unfold B; linarith only [hp', hy, hR', hL', hq, hgy]
  have hB' : B ≤ (1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) + (4.71 - 3 * p - 0.544 * r) - u -
      e := by
    unfold B; linarith only [hu, hr, he, hL, sq_nonneg p, mul_nonneg hg (sq_nonneg p)]
  have hs : 0.01735 * p ^ 2 * B ≤ s * ((1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) +
      (4.71 - 3 * p - 0.544 * r) - u - e) :=
    mul_le_mul (by unfold s; linarith only [sq_nonneg p]) hB' hB (by unfold s; positivity)
  -- the prices of `l`
  have h₁ : A * (L / 10 * k) ≤ A * (d * L) :=
    mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left hk hL]) hA
  have h₂ : 0.0165 * t * (L / 10) ≤ 0.00165 * (τ * A) * L := by
    linarith only [mul_le_mul_of_nonneg_right ht' hL]
  -- the weak direction
  have hG : 0 ≤ g + (0.05 + 0.19 * p ^ 2) + 0.08 * L := by positivity
  have h₃ : R * (0.05 + 0.19 * p ^ 2 + 0.08 * L + 0.202 * p * (g + (0.05 + 0.19 * p ^ 2) +
      0.08 * L)) + 0.08 * (1 + 0.202 * p) * (0.66 * R - 0.1089) ≤
      R * (A * (1 + 0.83 * m) - g) := by
    have h := mul_le_mul_of_nonneg_left hm (mul_nonneg hR hA)
    have h' := mul_nonneg (show 0 ≤ 0.08 * (1 + 0.202 * p) by positivity) (sq_nonneg (R - 0.33))
    have hA' : A = g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L) := rfl
    rw [hA'] at h ⊢
    linarith only [h, h']
  have h₄ : 0.0039 * R * L * (g + (0.05 + 0.19 * p ^ 2) + 0.08 * L) ≤ R * (0.039 * t * ℓ) := by
    have hle : g + (0.05 + 0.19 * p ^ 2) + 0.08 * L ≤ t := by
      refine le_trans ?_ ht
      unfold selfPA
      linarith only [hR]
    have := mul_le_mul hle hℓ (by positivity) (hG.trans hle)
    linarith only [mul_le_mul_of_nonneg_left this (mul_nonneg hR (by norm_num : (0 : ℝ) ≤ 0.039))]
  have h₅ := mul_le_mul_of_nonneg_left h₃ hc₂
  unfold selfPK
  dsimp only
  change _ + 0.01735 * p ^ 2 * B + _ - _ - _ - A * (c + d * L) - 0.00165 * (τ * A) * L + _ ≤ _
  linarith only [hs, h₁, h₂, h₄, h₅, hu, hL, sq_nonneg p, mul_nonneg hg (sq_nonneg p)]

end HarmonicMap
