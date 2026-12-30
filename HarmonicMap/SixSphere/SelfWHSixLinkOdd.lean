module

public import HarmonicMap.SixSphere.SelfWHSixSumOdd
public import HarmonicMap.SixSphere.SelfWHOneLow
public import HarmonicMap.SixSphere.SelfCylParity
import HarmonicMap.SixSphere.SelfCylFirst

/-!
# The odd low source of a smooth link

III.4F.2 of `main.tex`. The low mass is measured by the supplied
round harmonic, as in the weak energy allocation (RE11).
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

/-- Estimate (WH8) in a matched frame, with the cubic mass explicit. -/
theorem self_wh_six_link_odd {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (b m : 𝔽) (β γ s : ℝ) (hs : 12 * ‖b‖ ^ 2 + 160 * ‖m‖ ^ 2 ≤ s)
    {q : 𝓛} {S : ℝ → 𝓗} :
    let I := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let L := fun (z : ℝ) (η : 𝕋) => I (r z • (η : 𝔽)) + z • a
    let y := fun ξ => (⟪u ξ, a'⟫ : ℝ)
    let Y := fun ξ => (y ξ - y (-ξ)) / 2
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => Y (L z η))
    let w := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let M := ‖q‖ ^ 2
    let A := fun t => selfWHSixOBB (r t) * ⟪V t, w b⟫
    let B := fun t => selfWHSixOBV (r t) * ⟪V t, w b⟫
    let C := fun t => selfWHSixOVB (r t) * ⟪V t, w m⟫
    let D := fun t => selfWHSixOVV (r t) * ⟪V t, w m⟫
    let F := fun t => β * A t + γ * B t + β * C t + γ * D t
    selfCylProfile e (harmonicProj 6 3 (fun ξ : 𝕊 => y ξ)) S →
    selfCylProfile e q (fun t => (sphericalHarmonic 5 1).starProjection (S t)) →
    Integrable F ν ∧ |∫ t, F t ∂ν| ≤
      (15 + 8 * s) * M + (25 + 13.25 * s) * ((∫ t, ‖V t‖ ^ 2 ∂ν) - M) +
        s / (1 + 0.53 * s) * (Real.sqrt 0.8 * |β| + Real.sqrt 0.83 * |γ|) ^ 2 := by
  intro I a a' ν r L y Y V w M A B C D F hS hq
  obtain ⟨-, hy, -, -, hp⟩ := self_cyl_parity hu a' a
  let P := fun i => harmonicProj 6 i (fun ξ : 𝕊 => Y ξ)
  have he : P 3 = harmonicProj 6 3 (fun ξ : 𝕊 => y ξ) :=
    (hp _).trans (ite_eq_right (by decide))
  rw [← he] at hS
  have h₁ : T (P 1) = -P 1 := by
    have h : P 1 = harmonicProj 6 1 (fun ξ : 𝕊 => y ξ) := (hp _).trans (ite_eq_right (by decide))
    rw [h]
    exact self_cyl_first hu hA h₀ hM
  have h₂ : 2 < 3 → P 2 = 0 := fun _ => (hp _).trans (ite_eq_left (by decide))
  obtain ⟨cv, v, hv, hm, ho⟩ := self_wh_one_low (j := 3) hy e hT h₀ hM
    (by decide) (by decide) h₁ h₂ hS hq
  simp only [show (3 : ℕ) ≠ 2 by decide, ite_false] at hm ho
  have ht := self_wh_six_sum_odd a (e.norm_eq_one _) cv hv b m β γ s hs ho
  unfold M
  rw [← hm]
  exact ht

end HarmonicMap
