module

public import HarmonicMap.SixSphere.SelfAKCubic
public import HarmonicMap.SixSphere.SelfAKMatrix
public import HarmonicMap.SixSphere.SelfAKRate
public import HarmonicMap.SixSphere.SelfAKSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular contribution to the radially odd estimate

III.5A.2 of `main.tex`. Subtract the cost of the shifted cubic while
retaining the weight of the symmetric part at every radius.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The rates in (AK1) after the derivative estimates, in units of the radius. -/
theorem self_ak_odd_cost (z : Fin 6 → ℝ) (hz : (diagonal z).trace = 0)
    (S N : 𝕄) (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : ‖diagonal z‖ ≤ 7.114 * p)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (h : ℝ) :
    let s := r ^ 2
    let x := 1 - s
    let t := r * (26.775 + 3.519 * x - 0.14025 * x ^ 2)
    let T := diagonal z
    let θ := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin A w⟫
    let B := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 6 • Matrix.toEuclideanLin A w
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin S w⟫) • w -
        (Real.sqrt 6 * ‖w‖ ^ 2) • Matrix.toEuclideanLin S w)
    let F := fun w : 𝔽 => θ T w • B P w
    let C := fun η : 𝕋 => degreePart 5 3 F η + (Real.sqrt 3 * (-t / 4)) • H η
    let J := ∫ η : 𝕋, θ T η * ⟪B P η, B P η⟫ ∂σ
    (6.94 - 6.70 * p + 0.60 * x) * ‖S‖ ^ 2 + 13 * ‖N‖ ^ 2 - 8.76 * p ^ 2 * h ^ 2 ≤
      10.2 * ‖S‖ ^ 2 + (10.2 + 10.76) * ‖N‖ ^ 2 + J - (∫ η, ‖C η‖ ^ 2 ∂σ) / 155 := by
  intro s x t T θ B P H F C J
  let M := (Real.sqrt 24 / 4) • T
  let m := fun A D : 𝕄 => (A * M * Dᵀ).trace
  let I := ∫ η : 𝕋, ‖degreePart 5 3 F η‖ ^ 2 ∂σ
  let Q := (1 + 0.3 * t / 155) * m S S + 2 * (1 - 0.25 * t / 155) * m N S +
    m N N - (1 + 0.75 * t / 155) * h * (T * Sᵀ).trace
  have ht : Tᵀ = T := diagonal_transpose _
  have hx : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr hr')
  obtain ⟨-, ht₀, ht₁, -, ht₂⟩ := self_ak_lowering hr hr'
  have hq : -(max (6.70 * p + 1.944) (1.215 * ‖T‖)) * ‖S‖ ^ 2 - 7.51 * ‖N‖ ^ 2 -
      8.31 * p ^ 2 * h ^ 2 ≤ Q :=
    (self_ak_matrix z hz S N hs hs₀ hn hp hp' hk ht₀ ht₁ h).1
  have hc := self_ak_cubic T S N S ht hz hs hs₀ hn hs hs₀ h (-t / 4)
  have hi : I ≤ 1.35 * ‖T‖ ^ 2 * (‖S‖ ^ 2 + ‖N‖ ^ 2 + h ^ 2) := by
    rw [← self_ak_size S N hs hs₀ hn h]
    exact hc.1
  have hJ : J = m S S + 2 * m N S + m N N - h * (T * Sᵀ).trace :=
    (self_ak_angular T S N S ht hz hs hs₀ hn hs hs₀ h).1
  have hC : (∫ η, ‖C η‖ ^ 2 ∂σ) =
      I + 2 * (-t / 4) * (0.6 * m S S - m N S - 1.5 * h * (T * Sᵀ).trace) +
        3 * (-t / 4) ^ 2 * ‖S‖ ^ 2 := hc.2
  refine (self_ak_rates hp hp' (norm_nonneg T) hk hx ht₂ (sq_nonneg ‖S‖)
    (sq_nonneg ‖N‖) h hi hq).trans_eq ?_
  rw [hJ, hC]
  unfold Q
  ring

end HarmonicMap
