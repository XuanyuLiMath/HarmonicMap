module

public import HarmonicMap.Defs.SelfFL
public import HarmonicMap.SixSphere.SelfMVStrong
public import HarmonicMap.SixSphere.SelfMWWeak
public import HarmonicMap.SixSphere.SelfAngularCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mean terms in scalar form

III.7D.4 of `main.tex`: (FL1) after the use of (FI10), (FI11) and (FI26), in terms of the two
lengths and the inner product.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The two products with `j` in (FL1). -/
private theorem self_final_products (b v : 𝔽) :
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    ‖j‖ ^ 2 = 0.5476 * ‖b‖ ^ 2 - 6.29 * ⟪b, v⟫ + 18.0625 * ‖v‖ ^ 2 ∧
      ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ = 0.444 * ‖b‖ ^ 2 - 1.07 * ⟪b, v⟫ - 8.5 * ‖v‖ ^ 2 := by
  intro j
  constructor
  · unfold j
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  · unfold j
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm b v]
    ring

/-- The lower bound for (FL1) after the three estimates; `H` is the norm of the cubic matrix and
`w₀` its weight. -/
theorem self_final_mean (b v : 𝔽) {S B μ M l ℓ w C Ps w₀ H θ c k c₁ c₂ Nμ : ℝ}
    (hl : 0 ≤ l) (hℓ : l ≤ ℓ) (hw : Real.sqrt w ≤ 0.243)
    (hR' : (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857 + 10 * l ≤ 1.734) :
    let X := ‖b‖
    let V := ‖v‖
    let Y := ⟪b, v⟫
    let p := 52 * S / 6.85
    let R := (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let g := 20 * X ^ 2 + 280 * V ^ 2
    let m := Real.sqrt w
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)
    let t := A / (1 - m)
    let j := 0.5476 * X ^ 2 - 6.29 * Y + 18.0625 * V ^ 2
    let χ := 62.5 ^ 2 * ‖(0.74 : ℝ) • b - (4.25 : ℝ) • v‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R))
    0 ≤ p → p ≤ 1 →
    ((g ≤ 0.50 ∧ c₁ = 0.046 ∧ c₂ = 0.090) ∨ (g ≤ 1 ∧ c₁ = 0.048 ∧ c₂ = 0.066) ∨
      (g ≤ 5 / 3 ∧ c₁ = 0.044 ∧ c₂ = 0.052)) →
    1.31 * X ^ 2 - 0.28 * V ^ 2 - θ * Y + ℓ * (2.8125 * X ^ 2 + 6.72 * Nμ ^ 2) ≤ Ps / (1 - m) →
    A / (1 - m) * (C + w₀ * H ^ 2) ≤ A * (c + l * k) →
    0.00882 - 0.0012 * p ^ 2 + (1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * S ^ 2 +
        (1.126 - 9.15 * l - 0.31 * R) * l +
        (4.138 + selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + 10 * l)) -
          0.30 * χ) * X ^ 2 +
        (140.147 - 17 * l) * V ^ 2 - 0.722 * Y - 0.006 * X * V -
        l * R / (693 * 0.84) * (3.1 * X + 255 * V) ^ 2 - (0.704 + 0.114 * R ^ 2) * j +
        (62.5 * l / 14 * (0.444 * X ^ 2 - 1.07 * Y - 8.5 * V ^ 2) -
          l * (1.7 * X + 56.5 * V) ^ 2 / 24) + (4.71 - 3 * p - 0.544 * Real.sqrt (R * (10 * l))) *
          S ^ 2 +
        R * (-0.50 * j + c₁ * g + c₂ * (A * (1 + 0.83 * m) - g) + 0.039 * t * ℓ) +
        A * (1.31 * X ^ 2 - 0.28 * V ^ 2 - θ * Y + l * (2.8125 * X ^ 2)) - A * (c + l * k) +
        l * (0.15 + 0.57 * l) - 0.0165 * t * l ≤
      selfFLValue b v S B μ M l ℓ w C Ps - w₀ * t * H ^ 2 := by
  intro X V Y p R g m A t j χ hp hp' hc hP hF
  have hg : 0 ≤ g := by unfold g; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  obtain ⟨hj, hi⟩ := self_final_products b v
  have hW : R * (-0.50 * j + c₁ * g + c₂ * (A * (1 + 0.83 * m) - g) + 0.039 * t * ℓ) ≤
      -0.50 * R * j + 0.005 * B ^ 2 + 15.43 * (μ + 0.2 * B) ^ 2 +
        (g * (0.5837 * B ^ 2 - 1.855 * B * (μ + 0.2 * B) + 1.73 * (μ + 0.2 * B) ^ 2) -
          0.0002 * g * |B * (μ + 0.2 * B)|) +
        (A * (1 + 0.83 * m) - g) * (0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14) +
        t * ℓ * (2.8125 * B ^ 2 + 6.72 * μ ^ 2) := by
    have h := self_mw_weak B μ ‖(0.74 : ℝ) • b - (4.25 : ℝ) • v‖ g p l ℓ m c₁ c₂ hg hp hp' hl
      (hl.trans hℓ) hm hw hR' hc
    dsimp only at h
    rw [hj] at h
    exact h
  have hP' : A * (1.31 * X ^ 2 - 0.28 * V ^ 2 - θ * Y + l * (2.8125 * X ^ 2)) ≤ t * Ps := by
    have h₁ : t * Ps = A * (Ps / (1 - m)) := by unfold t; ring
    rw [h₁]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hP) hA
    have h₂ := mul_le_mul_of_nonneg_right hℓ (show 0 ≤ 2.8125 * X ^ 2 by positivity)
    have h₃ : 0 ≤ ℓ * (6.72 * Nμ ^ 2) := mul_nonneg (hl.trans hℓ) (by positivity)
    linarith only [h₂, h₃]
  have hM : 0 ≤ l * (16.5 * M ^ 2) := by positivity
  have he : 0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.15 * (0.08 * (R + 10 * l)) =
      0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + 10 * l) := by ring
  have hv : selfFLValue b v S B μ M l ℓ w C Ps =
      0.00882 - 0.0012 * p ^ 2 + (1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * S ^ 2 +
        (1.126 - 9.15 * l - 0.31 * R) * l +
        (4.138 + selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + 10 * l)) -
          0.30 * χ) * X ^ 2 +
        (140.147 - 17 * l) * V ^ 2 - 0.722 * Y - 0.006 * X * V -
        l * R / (693 * 0.84) * (3.1 * X + 255 * V) ^ 2 - (0.704 + 0.114 * R ^ 2) * j +
        (62.5 * l / 14 * (0.444 * X ^ 2 - 1.07 * Y - 8.5 * V ^ 2) -
          l * (1.7 * X + 56.5 * V) ^ 2 / 24) + (4.71 - 3 * p - 0.544 * Real.sqrt (R * (10 * l))) *
          S ^ 2 +
        (-0.50 * R * j + 0.005 * B ^ 2 + 15.43 * (μ + 0.2 * B) ^ 2 +
          (g * (0.5837 * B ^ 2 - 1.855 * B * (μ + 0.2 * B) + 1.73 * (μ + 0.2 * B) ^ 2) -
            0.0002 * g * |B * (μ + 0.2 * B)|) +
          (A * (1 + 0.83 * m) - g) * (0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14) +
          t * ℓ * (2.8125 * B ^ 2 + 6.72 * μ ^ 2)) + t * (-C + Ps) +
        l * (0.15 + 0.57 * l + 16.5 * M ^ 2) - 0.0165 * t * l := by
    have hx : χ = 62.5 ^ 2 * (0.5476 * ‖b‖ ^ 2 - 6.29 * ⟪b, v⟫ + 18.0625 * ‖v‖ ^ 2) /
        (4 * 107.8 * (1 - 1.63 * l - R)) := by unfold χ; rw [hj]
    rw [hx]
    unfold selfFLValue
    dsimp only
    rw [hi, hj, he]
  have hF' : t * (C + w₀ * H ^ 2) ≤ A * (c + l * k) := hF
  rw [hv]
  generalize l * R / (693 * 0.84) * (3.1 * X + 255 * V) ^ 2 = z₀
  linarith only [hW, hP', hM, hF']

end HarmonicMap
