module

public import HarmonicMap.SixSphere.SelfAKEvenCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# The angular bound in the even mode

III.5A.3 of `main.tex`. Scale the fixed mean by 54. In units of the radius,
the added linear term pays 54 times the squared norm of the mean.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The angular and constant terms of (5A.3) in units of the radius. -/
theorem self_ak_three (v S N : 𝕄) (hv : vᵀ = v) (hv₀ : v.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    {p t : ℝ} (hk : 54 * ‖v‖ ≤ 7.114 * p) (ht₁ : 0 ≤ t) (ht₂ : t ≤ 26.775) (h : ℝ) :
    let T := (54 : ℝ) • v
    let M := (Real.sqrt 24 / 4) • T
    let m := fun A D : 𝕄 => (A * M * Dᵀ).trace
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let W := T - (t / 2) • S
    let I := ∫ η : 𝕋, ‖selfAKProduct T P η‖ ^ 2 ∂σ
    let G := ∫ η : 𝕋, ‖selfAKCubic T P W (1 / 2) η‖ ^ 2 ∂σ
    let J := ∫ η : 𝕋, selfAKTheta T η * ⟪selfAKLinear P η, selfAKLinear P η⟫ ∂σ
    (54 - 0.005 * 54 ^ 2) * ‖v‖ ^ 2 +
      t * (0.27 * (v * Sᵀ).trace - 0.0335 * ‖S‖ ^ 2) +
      ((1 + 0.002 * t) * m S S + 2 * (1 - t / 600) * m N S + m N N - 0.216 * m S v -
        54 * h * ((1 + 0.005 * t) * (v * Sᵀ).trace - 0.54 * ‖v‖ ^ 2) -
        0.684 * p ^ 2 * (‖S‖ ^ 2 + ‖N‖ ^ 2 + h ^ 2)) ≤
      54 * ‖v‖ ^ 2 + (J - (I / 100 + (G - I) / 150)) := by
  intro T M m P W I G J
  have ht : Tᵀ = T := by unfold T; rw [transpose_smul, hv]
  have ht₀ : T.trace = 0 := by unfold T; rw [trace_smul, hv₀, smul_zero]
  have hk' : ‖T‖ = 54 * ‖v‖ := by
    unfold T
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 54)]
  have h₁ : (T * Sᵀ).trace = 54 * (v * Sᵀ).trace := by
    unfold T
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  have h₂ : m S T = 54 * m S v := by
    change (S * M * ((54 : ℝ) • v)ᵀ).trace = _
    rw [transpose_smul, Matrix.mul_smul (S * M), trace_smul, smul_eq_mul]
  have h₃ : (1 + 0.002 * t) * m S S + 2 * (1 - t / 600) * m N S + m N N - 0.004 * m S T -
      h * ((1 + 0.005 * t) * (T * Sᵀ).trace - 0.01 * ‖T‖ ^ 2) -
      0.684 * p ^ 2 * (‖S‖ ^ 2 + ‖N‖ ^ 2 + h ^ 2) -
      0.005 * ‖T‖ ^ 2 + t * (0.005 * (T * Sᵀ).trace - 0.0335 * ‖S‖ ^ 2) ≤
      J - (I / 100 + (G - I) / 150) :=
    self_ak_even_cost T S N ht ht₀ hs hs₀ hn (hk'.trans_le hk) ht₁ ht₂ h
  rw [hk', h₁, h₂] at h₃
  linarith only [h₃]

end HarmonicMap
