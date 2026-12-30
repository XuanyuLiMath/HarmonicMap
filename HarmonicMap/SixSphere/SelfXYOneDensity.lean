module

public import HarmonicMap.SixSphere.SelfXYOneIntegrable
public import HarmonicMap.SixSphere.SelfXYOneRadial
public import HarmonicMap.SixSphere.SelfXYOneBase
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Integrating the two angular costs of the seventh column

III.4C.1, `main.tex` lines 14643–14675. Use spherical disintegration
for the bracket and the axial energy. Only the actual functions
on the sphere need to be continuous at the poles.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The two norm bounds from the angular inequalities and (4C.1). -/
theorem self_xy_one_density (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (f g : 𝔼 → ℝ) (hf : Continuous fun ξ : 𝕊 => f ξ) (hg : Continuous fun ξ : 𝕊 => g ξ)
    (j : ℝ) (N D : ℝ → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun (u : 𝔼 → ℝ) z => ∫ η, u (F z η) ∂σ
    let L := fun t : ℝ =>
      6.25 * Real.sqrt (1 - t ^ 2) * (1 + 0.1 * t ^ 2) - 9.2 - 5.7 * t ^ 2 - 2.7 * (t ^ 2) ^ 2
    Integrable N ν → Integrable D ν → (∫ z, N z ∂ν) < 0.0728 →
    (∫ z, D z ∂ν) + 0.6 * (∫ ξ : 𝕊, g ξ ∂μ) < 0.48 →
    (∀ᵐ z ∂ν, M (fun x => f x ^ 2) z ≤
      (3.13 * (L z ^ 2 / 6) + 50.2 * N z + 54.45 * (D z + 0.6 * M g z)) * j ^ 2 ∧
      (M f z) ^ 2 ≤ (9 * N z + 8.76 * (D z + 0.6 * M g z)) * j ^ 2) →
    (∫ ξ : 𝕊, f ξ ^ 2 ∂μ) ≤ 6.43 ^ 2 * j ^ 2 ∧
      (∫ z, (M f z) ^ 2 ∂ν) ≤ 2.21 ^ 2 * j ^ 2 := by
  intro ν F M L iN iD hN hD hcost
  obtain ⟨im, iff', ef, -⟩ := self_xy_one_integrable B a h ha p hp f f hf hf
  simp only [← sq] at im iff' ef
  obtain ⟨ig, eg⟩ := self_angular_fubini B a h ha p hp g
    (integrable_sphere_of_continuous 6 _ hg)
  have iG : Integrable (M g) ν := ig.integral_prod_left
  have iX : Integrable (fun z => L z ^ 2 / 6) ν :=
    self_pair_integrable a ha (by unfold L; fun_prop)
  have hX : (∫ z, L z ^ 2 / 6 ∂ν) ≤ 1.91 ^ 2 := by
    rw [integral_div]
    exact self_xy_one_base a ha
  rw [eg] at hD
  rw [ef]
  exact self_xy_one_radial j iN iX iD iG iff' im (by linarith only [hN]) hX
    hD.le (hcost.mono fun _ h' => h'.1) (hcost.mono fun _ h' => h'.2)

end HarmonicMap
