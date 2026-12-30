module

public import HarmonicMap.SixSphere.SelfAKDiagonalSplit
public import HarmonicMap.SixSphere.SelfAKSquareHeight
public import HarmonicMap.SixSphere.SelfAKOddSquare
public import HarmonicMap.SixSphere.SelfAKLinearContinuous
import Mathlib.Tactic.Ring

/-!
# The integrated cubic comparison in the odd height mode

III.5A.1 of `main.tex`. The projection costs precisely the difference between the shifted
square and the cubic energy in the radially odd mode.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_odd_integral_aux {e q c : ℝ} (he : e = q - c) (r d j : ℝ) :
    d + r * (j - c) + r * q ≤ r * 0 + (d + r * (j + e)) := by
  rw [he]
  exact le_of_eq (by ring)

/-- The radially odd comparison with the degree-three square of weight 155. -/
theorem self_ak_odd_integral (d : 𝔼) (hd : ‖d‖ = 1)
    (T : 𝕄) (b : ℝ → 𝔽 → 𝔽) (cb : IsAngularL2Family (fun z η => b z η))
    (S N : ℝ → 𝕄) (h : ℝ → ℝ)
    (cS : ContinuousOn S (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (ch : ContinuousOn h (Icc (-1) 1))
    (U : ℝ → ℝ) (cU : ContinuousOn U (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), d⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let G := fun z => selfAKOddRaw T (S z) (N z) (h z) z
    let D := fun z => selfAKDiagonal (S z) (N z) (h z) z
    let t := selfAKRatio
    let A := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
    let J := fun z => ∫ η : 𝕋, selfAKTheta T η *
      ⟪selfAKLinear (A z) η, selfAKLinear (A z) η⟫ ∂σ
    let B := fun z => degreePart 5 3 (b z)
    let C := fun z => selfAKCubic T (A z) (S z) (-t z / 4)
    let E := fun z => ∫ η : 𝕋, 155 * ‖B z η‖ ^ 2 + 2 * ⟪C z η, B z η⟫ ∂σ
    let Q := fun z => ∫ η : 𝕋, 155 * ‖B z η + (155 : ℝ)⁻¹ • C z η‖ ^ 2 ∂σ
    let V := fun z => U z + D z + r z * (J z + E z)
    Integrable (fun z => U z + G z) ρ →
    Integrable (fun z => r z * Q z) ρ ∧ Integrable V ρ ∧
    (∫ z, U z + G z ∂ρ) + (∫ z, r z * Q z ∂ρ) ≤ ∫ z, V z ∂ρ := by
  intro ρ r G D t A J B C E Q V iG
  have cA : ContinuousOn A (Icc (-1) 1) :=
    (cS.add cN).sub ((ch.div_const _).smul continuousOn_const)
  obtain ⟨cE, cQ, he⟩ := self_ak_odd_square T (b := b) cb cA cS self_ak_ratio.1.continuousOn
  have hq := self_ak_square_height d hd (F := G) (c := 0)
    cQ cU (self_ak_diagonal_continuous cS cN ch) (self_ak_linear_continuous T cA) cE iG
  have hp (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      G z + r z * Q z ≤ r z * 0 + (D z + r z * (J z + E z)) := by
    unfold G
    rw [(self_ak_diagonal_split T (S z) (N z) (h z) 0 hz).1]
    exact ak_odd_integral_aux (he z hz) _ _ (J z)
  obtain ⟨iQ, iV, h⟩ := hq hp
  rw [mul_zero, zero_add] at h
  exact ⟨iQ, iV, h⟩

end HarmonicMap
