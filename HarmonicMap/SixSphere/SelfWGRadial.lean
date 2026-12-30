module

public import HarmonicMap.SixSphere.SelfWGIntegrable
public import HarmonicMap.SixSphere.SelfWGReflect
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Module

/-!
# Radial integration of the remaining first-mode interactions

III.4G.1–3 of `main.tex`. Restore the original sign of the coefficient at the
reflected height and integrate the paired estimate away from the poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Integrated first-mode budget before applying the smooth-link identities. -/
theorem self_wg_radial (n : 𝔼) (hn : ‖n‖ = 1) (m b : 𝔽) (β Y α p t : ℝ)
    {B : Fin 6 → ℝ → 𝓗} {V E O : ℝ → 𝓗} {e f : ℝ → ℝ}
    (hb : ∀ i, ContinuousOn (B i) (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (he : ContinuousOn E (Icc (-1) 1)) (ho : ContinuousOn O (Icc (-1) 1))
    (he₀ : ContinuousOn e (Icc (-1) 1)) (hf : ContinuousOn f (Icc (-1) 1))
    (hp : ∀ z ∈ Icc (-1 : ℝ) 1, E z = (2 : ℝ)⁻¹ • (V z - V (-z)) ∧
      O z = (2 : ℝ)⁻¹ • (V z + V (-z))) (hl : α ^ 2 ≤ 0.1) (hp' : p ^ 2 ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let v := m + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let s := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let L := 10 * α ^ 2
    let W := 15.375 - 10 / (1 + 5.5 * P)
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let h := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt (α ^ 2) + 0.369 * Real.sqrt R) ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * L)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let w := fun z : ℝ => 0.69 * β - 3.5 * (Y / 10) + (z ^ 2 - 1 / 7) * (0.45 * β + 1.5 * (Y / 10))
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let M := fun z => 8.62 * r z * p * (‖E z‖ ^ 2 + ‖O z‖ ^ 2)
    let K := fun z => selfWHTenD false (z ^ 2) R (α ^ 2) * ‖E z‖ ^ 2 +
      selfWHTenD true (z ^ 2) R (α ^ 2) * ‖O z‖ ^ 2 +
      2 * selfWHTenK (z ^ 2) R (α ^ 2) * ‖E z‖ * ‖O z‖
    let I := fun z => e z * ⟪E z, X (J z)⟫ + f z * ⟪O z, X (J z)⟫
    let U := fun z => 62.5 * (α * z - w z) * ⟪V z, ∑ i, (j i : ℝ) • B i z⟫
    let F := fun z => (22.875 + (selfWHOnePhi (1 - z ^ 2) - 28.65) + 3.65 * s -
      selfWDHO (z ^ 2) s + 5.23 * s + 8.88 * (A - s)) * ‖E z‖ ^ 2 +
      (40.225 + 6 * s - selfWDHE (z ^ 2) + 12 * t - 14 * s) * ‖O z‖ ^ 2
    let C := fun z => (W + 6 * s) * e z ^ 2 + 36 * s * f z ^ 2
    let D := fun z => ∑ i, ‖B i z‖ ^ 2
    P + R + 1.63 * α ^ 2 ≤ 1 - 0.429 * p ^ 2 → A ≤ t →
    Integrable M ν ∧ Integrable K ν ∧ Integrable I ν ∧ Integrable U ν ∧
      Integrable F ν ∧ Integrable C ν ∧ Integrable D ν ∧
      (∫ z, M z ∂ν) + (∫ z, K z ∂ν) + (∫ z, I z ∂ν) + (∫ z, U z ∂ν) ≤
        (∫ z, F z ∂ν) + (∫ z, C z ∂ν) + h * ∫ z, D z ∂ν := by
  intro ν v g s j P R L W A h r w J X M K I U F C D hB ht
  obtain ⟨iM, iK, iI, iU, iF, iC, iD⟩ := self_wg_integrable n hn m b β Y α p t hb hv he ho he₀ hf
  refine ⟨iM, iK, iI, iU, iF, iC, iD, self_wg_reflect n h iM iK iI iU iF iC iD ?_⟩
  filter_upwards [(self_angular_poles n hn).1] with z hz
  have hz' := sub_pos.mp hz
  obtain ⟨h₁, h₂⟩ := hp z (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp hz'.le))
  have h₃ : E z + O z = V z := by rw [h₁, h₂]; module
  have h₄ : O z - E z = V (-z) := by rw [h₁, h₂]; module
  have h₅ : w (-z) = w z := by unfold w; rw [neg_sq]
  have hk := self_wg_slice m b β Y α p t z (e z) (f z) (fun i => B i z)
    (fun i => B i (-z)) (E z) (O z) hz' hl hp' hB ht
  change M z + K z + I z + (U z + U (-z)) / 2 ≤ F z + C z + h * ((D z + D (-z)) / 2)
  unfold U
  rw [h₅, mul_neg, ← h₃, ← h₄]
  exact hk

end HarmonicMap
