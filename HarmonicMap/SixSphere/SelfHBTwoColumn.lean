module

public import HarmonicMap.SixSphere.SelfHBTwoProfile
public import HarmonicMap.SixSphere.SelfCylResolve
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Degree two in the round decomposition

III.5D.2 and III.6A.1 of `main.tex`. Keep all the row data
so the mean, linear mode and tail can use the same decomposition.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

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

/-- Mass and full kinetic contribution on angular degree two in either antipodal sector. -/
theorem self_hb_two_column {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 6) (odd : Bool) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let c : ℝ := if odd then -1 else 1
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t i => harmonicProj 5 2 (fun η : 𝕋 => F t η i)
    let X := fun t i => harmonicProj 5 2 (fun η : 𝕋 => D t η i)
    let y := fun ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := if odd then (fun ξ => (y ξ - y (-ξ)) / 2) else (fun ξ => (y ξ + y (-ξ)) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => H ξ)
    let V := fun i t => harmonicProj 5 i (fun η : 𝕋 => H (Z t η))
    let W := fun i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt H) (Z t η) a)
    let A := fun i t => (‖W i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i t‖ ^ 2) / (1 - t ^ 2)
    let E := fun t => (‖X t k‖ ^ 2 + 12 * ‖x t k‖ ^ 2) / (1 - t ^ 2)
    ∃ p : ℕ → ℕ → 𝓛,
      (∀ j, ∃ U : ℝ → 𝓗, selfCylProfile e (P j) U ∧
        ∀ i, selfCylProfile e (p j i) (fun z => (sphericalHarmonic 5 i).starProjection (U z))) ∧
      (∀ j i, p j i ∈ sphericalHarmonic 6 j ∧ T (p j i) = ((-1 : ℝ) ^ (j + i)) • p j i ∧
        (j < i → p j i = 0)) ∧
      (∀ j, ‖p j 0‖ ^ 2 = (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * H ξ ∂μ) ^ 2) ∧
      (∀ j, (∑ i ∈ Finset.range (j + 1), p j i) = P j ∧
        (∑ i ∈ Finset.range (j + 1), ‖p j i‖ ^ 2) = ‖P j‖ ^ 2 ∧
        ∀ i k, i ≠ k → ⟪p j i, p j k⟫ = 0) ∧
      (∀ i, HasSum (fun j => ‖p j i‖ ^ 2) (∫ t, ‖V i t‖ ^ 2 ∂ν) ∧
        Integrable (A i) ν ∧ Summable (fun j => sphericalEigenvalue 6 j * ‖p j i‖ ^ 2) ∧
        (∫ t, A i t ∂ν) ≤ ∑' j, sphericalEigenvalue 6 j * ‖p j i‖ ^ 2) ∧
      HasSum (fun j => ‖p j 2‖ ^ 2) (∫ t, ‖x t k‖ ^ 2 ∂ν) ∧ Integrable E ν ∧
      (∫ t, E t ∂ν) ≤ ∑' j, sphericalEigenvalue 6 j * ‖p j 2‖ ^ 2 := by
  intro B a r Z q d c F D x X y H ν P V W A E
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨he, ho, -⟩ := self_cyl_parity hu (f k.castSucc) a
  have hH : ContDiffOn ℝ ∞ (homExt H) {0}ᶜ := by
    unfold H
    split
    · exact ho
    · exact he
  obtain ⟨p, hU, hp, hz, hr, hs⟩ := self_cyl_resolve_profiles hH e hT h₀ hM
  obtain ⟨hv, hw⟩ := self_hb_two_profile hu e f k odd
  have ht : ∀ᵐ t ∂ν, t ∈ Ioo (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a ha).1] with t h
    exact ⟨by nlinarith, by nlinarith⟩
  have hm : (∫ t, ‖V 2 t‖ ^ 2 ∂ν) = ∫ t, ‖x t k‖ ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ht] with t h
    exact congrArg (fun v => ‖v‖ ^ 2) (hv t (Ioo_subset_Icc_self h))
  have hE : A 2 =ᵐ[ν] E := by
    filter_upwards [ht] with t h
    have h₁ : V 2 t = x t k := hv t (Ioo_subset_Icc_self h)
    have h₂ : W 2 t = X t k := hw t h
    unfold A E
    rw [h₁, h₂, show sphericalEigenvalue 5 2 = 12 by norm_num [sphericalEigenvalue]]
  obtain ⟨hu', hi, -, hb⟩ := hs 2
  refine ⟨p, hU, hp, hz, hr, hs, ?_, hi.congr hE, ?_⟩
  · rw [← hm]
    exact hu'
  · rw [← integral_congr_ae hE]
    exact hb

end HarmonicMap
