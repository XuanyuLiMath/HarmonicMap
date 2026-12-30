module

public import HarmonicMap.SixSphere.SelfCylResolve
public import HarmonicMap.SixSphere.SelfCylEquator
public import HarmonicMap.SixSphere.SelfCylEvenRate
import HarmonicMap.SixSphere.SelfWDSixCoordinates

/-!
# Angular degree two in the round decomposition

III.2A.1 and III.4E.3 of `main.tex`. Apply the ordinary
gap of six at the equator on odd input, then retain the unused
round mass of all other angular degrees.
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

/-- The two prices in §4E.3 and the common orthogonal decomposition that supplies them. -/
theorem self_cyl_prices {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    ∃ p : ℕ → ℕ → 𝓛,
      (∀ j, ∃ W : ℝ → 𝓗, selfCylProfile e (P j) W ∧
        ∀ i, selfCylProfile e (p j i) (fun z => (sphericalHarmonic 5 i).starProjection (W z))) ∧
      (∀ j i, p j i ∈ sphericalHarmonic 6 j ∧ T (p j i) = ((-1 : ℝ) ^ (j + i)) • p j i ∧
        (j < i → p j i = 0)) ∧
      (∀ j, ‖p j 0‖ ^ 2 = (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ) ^ 2) ∧
      (∀ j, (∑ i ∈ Finset.range (j + 1), p j i) = P j ∧
        (∑ i ∈ Finset.range (j + 1), ‖p j i‖ ^ 2) = ‖P j‖ ^ 2 ∧
        ∀ i k, i ≠ k → ⟪p j i, p j k⟫ = 0) ∧
      (∀ i, HasSum (fun j => ‖p j i‖ ^ 2) (∫ t, ‖V i t‖ ^ 2 ∂ν) ∧
        Summable (fun j => sphericalEigenvalue 6 j * ‖p j i‖ ^ 2)) ∧
      (Integrable (fun t => (12 / Real.sqrt (1 - t ^ 2) ^ 2 - 11.26) * ‖V 2 t‖ ^ 2) ν ∧
        (∫ t, (12 / Real.sqrt (1 - t ^ 2) ^ 2 - 11.26) * ‖V 2 t‖ ^ 2 ∂ν) ≤
          ∑' j, (sphericalEigenvalue 6 j - 11.26) * ‖p j 2‖ ^ 2) ∧
      ((∀ ξ, y (-ξ) = -y ξ) →
        Integrable (fun t => (8 / Real.sqrt (1 - t ^ 2) ^ 2 - 2) * ‖V 2 t‖ ^ 2) ν ∧
        (∫ t, (8 / Real.sqrt (1 - t ^ 2) ^ 2 - 2) * ‖V 2 t‖ ^ 2 ∂ν) ≤
          ∑' j, (2 / 3 * sphericalEigenvalue 6 j - 6) * ‖p j 2‖ ^ 2) := by
  intro I a F V ν P
  obtain ⟨p, hw, hp, hz, hr, hs⟩ := self_cyl_resolve_profiles hy e hT h₀ hM
  refine ⟨p, hw, hp, hz, hr, fun i => ⟨(hs i).1, (hs i).2.2.1⟩, ?_⟩
  obtain ⟨φ, U, -, -, hd⟩ := self_cyl_field hy e
  obtain ⟨-, cv, cd, hv⟩ := hd 2
  obtain ⟨hm, hi, he, hb⟩ := hs 2
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  refine ⟨self_cyl_even_rate a ha cv cd (fun j => p j 2) hm hi he hb, fun ho => ?_⟩
  refine self_cyl_odd_rate a ha cv cd (fun j => p j 2) hm hi he hb ?_
  exact self_wd_six_coordinates a ha cv cd (fun _ => harmonicProj_mem _ _ _)
    (fun _ => harmonicProj_mem _ _ _) (self_cyl_equator hy ho e) hv

end HarmonicMap
