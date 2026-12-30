module

public import HarmonicMap.SixSphere.SelfAKNet
public import HarmonicMap.SixSphere.SelfAKRate
public import HarmonicMap.SixSphere.SelfAKExpand
public import HarmonicMap.SixSphere.SelfAKSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cubic correction in the even comparison

III.5A.3 of `main.tex`. Separate the projected product at rate 1/100 and the
change from the lowering shift at rate 1/150.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The even angular multiplier after paying for the cubic shift of (5A.2).
This includes a conservative charge of 1/100 on the unshifted mass. -/
theorem self_ak_even_cost (T S N : 𝕄) (ht : Tᵀ = T) (ht₀ : T.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    {p t : ℝ} (hk : ‖T‖ ≤ 7.114 * p) (ht₁ : 0 ≤ t) (ht₂ : t ≤ 26.775) (h : ℝ) :
    let M := (Real.sqrt 24 / 4) • T
    let m := fun A D : 𝕄 => (A * M * Dᵀ).trace
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let W := T - (t / 2) • S
    let I := ∫ η : 𝕋, ‖selfAKProduct T P η‖ ^ 2 ∂σ
    let G := ∫ η : 𝕋, ‖selfAKCubic T P W (1 / 2) η‖ ^ 2 ∂σ
    let J := ∫ η : 𝕋, selfAKTheta T η * ⟪selfAKLinear P η, selfAKLinear P η⟫ ∂σ
    (1 + 0.002 * t) * m S S + 2 * (1 - t / 600) * m N S + m N N - 0.004 * m S T -
      h * ((1 + 0.005 * t) * (T * Sᵀ).trace - 0.01 * ‖T‖ ^ 2) -
      0.684 * p ^ 2 * (‖S‖ ^ 2 + ‖N‖ ^ 2 + h ^ 2) -
      0.005 * ‖T‖ ^ 2 + t * (0.005 * (T * Sᵀ).trace - 0.0335 * ‖S‖ ^ 2) ≤
      J - (I / 100 + (G - I) / 150) := by
  intro M m P W I G J
  have hw : Wᵀ = W := by unfold W; rw [transpose_sub, transpose_smul, ht, hs]
  have hw₀ : W.trace = 0 := by
    unfold W
    rw [trace_sub, trace_smul, ht₀, hs₀, smul_zero, sub_zero]
  have hc := self_ak_cubic T S N W ht ht₀ hs hs₀ hn hw hw₀ h (1 / 2)
  have hi : I / 100 ≤ 0.684 * p ^ 2 * (‖S‖ ^ 2 + ‖N‖ ^ 2 + h ^ 2) := by
    rw [← self_ak_size S N hs hs₀ hn h]
    exact (self_ak_multiplier_rates (norm_nonneg T) hk (sq_nonneg ‖P‖) hc.1).2
  have hJ : J = m S S + 2 * m N S + m N N - h * (T * Sᵀ).trace :=
    (self_ak_angular T S N W ht ht₀ hs hs₀ hn hw hw₀ h).1
  have hG : G = I + 2 * (1 / 2) * (0.6 * m S W - m N W - 1.5 * h * (T * Wᵀ).trace) +
      3 * (1 / 2) ^ 2 * ‖W‖ ^ 2 := hc.2
  obtain ⟨h₁, h₂, h₃, h₄⟩ := self_ak_expand T S N ht hn t
  change m S W = m S T - t / 2 * m S S at h₁
  change m N W = -(t / 2) * m N S at h₂
  change (T * Wᵀ).trace = ‖T‖ ^ 2 - t / 2 * (T * Sᵀ).trace at h₃
  change ‖W‖ ^ 2 = ‖T‖ ^ 2 - t * (T * Sᵀ).trace + t ^ 2 / 4 * ‖S‖ ^ 2 at h₄
  rw [hJ, hG, h₁, h₂, h₃, h₄]
  have h₅ : 0.00125 * t ≤ 0.0335 := by linarith only [ht₂]
  linarith only [hi, mul_le_mul_of_nonneg_right h₅ (mul_nonneg ht₁ (sq_nonneg ‖S‖))]

end HarmonicMap
