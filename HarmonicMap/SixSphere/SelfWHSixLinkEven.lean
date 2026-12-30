module

public import HarmonicMap.SixSphere.SelfWHSixSumEven
public import HarmonicMap.SixSphere.SelfWHOneLow
public import HarmonicMap.SixSphere.SelfCylParity
import HarmonicMap.SixSphere.SelfCylFirst

/-!
# The even low source of a smooth link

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

/-- Estimate (WH7) in a matched frame, with the quadratic mass explicit. -/
theorem self_wh_six_link_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (b m : 𝔽) (α s : ℝ) (hs : 12 * ‖b‖ ^ 2 + 160 * ‖m‖ ^ 2 ≤ s)
    {q : 𝓛} {S : ℝ → 𝓗} :
    let I := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let L := fun (z : ℝ) (η : 𝕋) => I (r z • (η : 𝔽)) + z • a
    let y := fun ξ => (⟪u ξ, a'⟫ : ℝ)
    let Y := fun ξ => (y ξ + y (-ξ)) / 2
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => Y (L z η))
    let w := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let M := ‖q‖ ^ 2
    let A := fun t => t * selfWHSixEB (r t) * ⟪V t, w b⟫
    let B := fun t => t * selfWHSixEV (r t) * ⟪V t, w m⟫
    let F := fun t => α * (A t + B t)
    selfCylProfile e (harmonicProj 6 2 (fun ξ : 𝕊 => y ξ)) S →
    selfCylProfile e q (fun t => (sphericalHarmonic 5 1).starProjection (S t)) →
    Integrable F ν ∧ |∫ t, F t ∂ν| ≤
      M + 32.35 * s * ((∫ t, ‖V t‖ ^ 2 ∂ν) - M) +
        α ^ 2 * (1.7 * ‖b‖ + 56.5 * ‖m‖) ^ 2 / 24 + 0.20 * α ^ 2 := by
  intro I a a' ν r L y Y V w M A B F hS hq
  obtain ⟨hy, -, -, hp, -⟩ := self_cyl_parity hu a' a
  let P := fun i => harmonicProj 6 i (fun ξ : 𝕊 => Y ξ)
  have he : P 2 = harmonicProj 6 2 (fun ξ : 𝕊 => y ξ) :=
    (hp _).trans (ite_eq_left (by decide))
  rw [← he] at hS
  have h₁ : T (P 1) = -P 1 := by
    have h : P 1 = 0 := (hp _).trans (ite_eq_right (by decide))
    rw [h, map_zero, neg_zero]
  have h₂ : 2 < 2 → P 2 = 0 := by omega
  obtain ⟨cv, v, hv, hm, ho⟩ := self_wh_one_low (j := 2) hy e hT h₀ hM
    (by decide) (by decide) h₁ h₂ hS hq
  simp only [ite_true] at hm ho
  have ht := self_wh_six_sum_even a (e.norm_eq_one _) cv hv b m α s hs ho
  unfold M
  rw [← hm]
  exact ht

end HarmonicMap
