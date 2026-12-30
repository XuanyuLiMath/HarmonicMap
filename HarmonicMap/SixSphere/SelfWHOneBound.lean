module

public import HarmonicMap.SixSphere.SelfWHOneLow
public import HarmonicMap.SixSphere.SelfCylParity
import HarmonicMap.SixSphere.SelfWHSixSplit
import Mathlib.Tactic.FunProp

/-!
# Quadratic mass of the even first angular mode

III.4F.2, (WH7) of `main.tex`. Removing the degree-two profile
leaves an orthogonal residual. Its nonnegative mass bounds the
quadratic contribution by the full angular mass.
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
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The quadratic term in (WH7) has at most the total mass of the even first angular mode. -/
theorem self_wh_one_bound {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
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
    selfCylProfile e (harmonicProj 6 2 (fun ξ : 𝕊 => y ξ)) S →
    selfCylProfile e q (fun t => (sphericalHarmonic 5 1).starProjection (S t)) →
    ‖q‖ ^ 2 ≤ ∫ t, ‖V t‖ ^ 2 ∂ν := by
  intro I a a' ν r L y Y V hS hq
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
  have hh : ContinuousOn (fun t => r t * t) (Icc (-1) 1) := by unfold r; fun_prop
  have hs := self_wh_six_split a (e.norm_eq_one _) hh cv v (ho v hv).2
  apply sub_nonneg.mp
  rw [← hm, ← hs]
  exact integral_nonneg fun _ => sq_nonneg _

end HarmonicMap
