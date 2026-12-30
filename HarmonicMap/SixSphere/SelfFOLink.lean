module

public import HarmonicMap.SixSphere.SelfFOVector
public import HarmonicMap.SixSphere.SelfFOProfiles
public import HarmonicMap.SixSphere.SelfXOMatchedGap
public import HarmonicMap.Defs.SelfWSPenalty
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The odd average on a smooth link

III.5D.4 of `main.tex`. Use the same frame, quadratic coefficient and
spherical multiplier as in the original strong comparison.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Estimate (FO3) on all six odd averages with the matched round multiplier. -/
theorem self_fo_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {d₀ : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let Y := fun t (i : Fin 6) => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t (i : Fin 6) => ∫ η, (⟪conformalField u a (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (Y t i - Y (-t) i) / 2)
    let D := fun t => WithLp.toLp 2 (fun i => (H t i + H (-t) i) / 2)
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let α := d₀ (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
    let Y₀ := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let m := π₀ (sphereAverage u)
    let b := π₀ B₀
    let v := m + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let R := selfWRSixR β Y₀
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let ρ := 1 - 1.63 * α ^ 2
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (ρ - R))
    let A := selfWSScale u e f d₀
    let o := fun j => WithLp.toLp 2 (fun i : Fin 6 => selfZonalCoeff ν (fun t => F t i) j)
    let W := fun k => selfFOWeight (2 * k + 3) * ‖o (2 * k + 3)‖ ^ 2
    let V := fun t => (6.3536 + 1.14 * s t) * ‖D t‖ ^ 2 + selfFEPotential t * ‖F t‖ ^ 2
    let c := fun t => 1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ +
      (3.26 + 5.76 * p ^ 2) * s t + selfFOH g
    let C := fun t => c t * ‖F t‖ ^ 2
    p < 1 → α ^ 2 ≤ 0.10 →
    (1.049 + 1.30 * α ^ 2) * ((0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * α ^ 2 + 0.269 * p ^ 2 < 1 →
    Summable W ∧ Integrable V ν ∧ Integrable C ν ∧
      (∫ t, C t ∂ν) + (0.84 + 0.38 * τ) * ‖o 3‖ ^ 2 ≤ (∫ t, V t ∂ν) + A * ∑' k, W k := by
  intro B a ν s X Y H F D M₀ ρ₀ S₀ p α B₀ π₀ β Y₀ m b v g R τ j ρ χ A o W V c C hp hα h₃
  have h := self_fo_profiles hu hA
  have hg : 0 ≤ g := by unfold g; positivity
  have hτ : τ ≤ g := by unfold τ g; linarith only [sq_nonneg ‖b‖, sq_nonneg ‖v‖]
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hp' : p ^ 2 ≤ 1 := by nlinarith only [hp₀, hp]
  have hR : 0 ≤ R := by unfold R selfWRSixR; positivity
  have hL : g + 0.05 + 0.075 * p ^ 2 ≤ A := by
    change _ ≤ g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * α ^ 2)
    linarith only [hR, sq_nonneg α, sq_nonneg p]
  have hχ : 2.6 * χ ≤ selfXOQ g + 0.27 :=
    (self_xo_matched_gap f B₀ (sphereAverage u) (sq_nonneg α) hα h₃).2.2.2.1
  exact self_fo_vector a (e.norm_eq_one _) (F := F) (D := D)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.2.1)
    (fun i => (h i).2.2.1) hg hτ hp' hL hχ (fun i => (h i).2.2.2.2)

end HarmonicMap
