module

public import HarmonicMap.SixSphere.SelfWZIntegrable
public import HarmonicMap.SixSphere.SelfWZRestore
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Module

/-!
# Recovery of the two low sources at opposite heights

III.4G.4 of `main.tex`. The terms involving the angular model remain in the
sum with the degree-zero neighbor of the weak first harmonic.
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

/-- The zero-to-one pairing, model terms, and two shifts give (WH6) and the mean remainder. -/
theorem self_wz_radial (n : 𝔼) (hn : ‖n‖ = 1) (b v : 𝔽) (β Y α : ℝ)
    {y₀ : ℝ → ℝ} {V E O : ℝ → 𝓗} (hy : ContinuousOn y₀ (Icc (-1) 1))
    (hv : ContinuousOn V (Icc (-1) 1)) (he : ContinuousOn E (Icc (-1) 1))
    (ho : ContinuousOn O (Icc (-1) 1))
    (hp : ∀ z ∈ Icc (-1 : ℝ) 1, E z = (2 : ℝ)⁻¹ • (V z - V (-z)) ∧
      O z = (2 : ℝ)⁻¹ • (V z + V (-z))) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let d := fun z : ℝ => 37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K - (3.5 + 7 * Λ) * α * z
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let W := fun z : ℝ => X v + (2.625 * z ^ 2 - 0.575) • X b
    let T := fun z => y₀ z * ⟪V z, X (J z)⟫ +
      (62.5 * (α * z - w z) * ⟪V z, X j⟫ + 2 * r z * d z * ⟪X j, V z⟫)
    let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
    let η₀ := fun z => (y₀ z + y₀ (-z)) / 2 - selfWRSixF β Y (z ^ 2)
    let I := fun z => e₀ z * ⟪E z, X (J z)⟫ + η₀ z * ⟪O z, X (J z)⟫
    let L := fun z => 2 * (α * z) * r z * (selfAWU 6 (z ^ 2) - selfAWU 0 (z ^ 2)) * ⟪E z, W z⟫ +
      2 * r z * (selfAWC 0 β Y (z ^ 2) - selfAWC 6 β Y (z ^ 2)) * ⟪O z, W z⟫
    let B := fun (p : ℝ → 𝓗) z => (⟪p z, X b⟫ : ℝ)
    let U := fun (p : ℝ → 𝓗) z => (⟪p z, X v⟫ : ℝ)
    let P := fun p z => U p z + (2.625 * z ^ 2 - 0.575) * B p z
    let Q := fun p z => 0.74 * B p z - 4.25 * U p z
    let H := fun p z => selfWJCoeffB (r z) * B p z + selfWJCoeffV (r z) * U p z
    let A := fun z => α * z * (H E z +
      2 * r z * (selfAWU 6 (z ^ 2) - selfAWU 0 (z ^ 2)) * P E z +
      (62.5 - (7 + 14 * Λ) * r z) * Q E z)
    let D := fun z => H O z * selfWRSixF β Y (z ^ 2) +
      2 * r z * (selfAWC 0 β Y (z ^ 2) - selfAWC 6 β Y (z ^ 2)) * P O z +
      selfWHSixL (r z) h K * Q O z
    Integrable T ν ∧ Integrable L ν ∧ Integrable I ν ∧ Integrable A ν ∧ Integrable D ν ∧
    (∫ z, T z ∂ν) + (∫ z, L z ∂ν) = (∫ z, I z ∂ν) + (∫ z, A z ∂ν) + ∫ z, D z ∂ν := by
  intro ν r h K Λ w d j J X W T e₀ η₀ I L B U P Q H A D
  obtain ⟨it, il, ii, ia, id⟩ := self_wz_integrable n hn b v β Y α hy hv he ho
  refine ⟨it, il, ii, ia, id, self_wz_restore n it il ii ia id ?_⟩
  filter_upwards [(self_angular_poles n hn).1] with z hz
  obtain ⟨h₁, h₂⟩ := hp z (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le))
  have h₃ : E z + O z = V z := by rw [h₁, h₂]; module
  have h₄ : O z - E z = V (-z) := by rw [h₁, h₂]; module
  have hr : r (-z) = r z := by unfold r; rw [neg_sq]
  have hw : w (-z) = w z := by unfold w; rw [neg_sq]
  have hj : J (-z) = J z := by unfold J; rw [hr]
  change (T z + T (-z)) / 2 + L z = I z + A z + D z
  unfold T d
  rw [hw, hj, hr, neg_sq, mul_assoc (3.5 + 7 * Λ) α z, mul_assoc (3.5 + 7 * Λ) α (-z),
    mul_neg α z, ← h₃, ← h₄]
  exact self_wz_sources b v β Y (z ^ 2) (r z) (α * z) (y₀ z) (y₀ (-z))
    (Real.sq_sqrt hz.le) (E z) (O z)

end HarmonicMap
