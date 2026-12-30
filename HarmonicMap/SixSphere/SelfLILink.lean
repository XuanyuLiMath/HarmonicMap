module

public import HarmonicMap.SixSphere.SelfLIFour
public import HarmonicMap.SixSphere.SelfLISplit
public import HarmonicMap.SixSphere.SelfLEMean
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfSCProfiles
import Mathlib.Tactic.FunProp

/-!
# The fixed pairing for a smooth link

III.6B.1 and III.6C.2 of `main.tex`. Apply (EV4) to precisely the mean
left after removing the constant and quadratic modes.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Equation (EV4) as the difference of the two fixed pairings in the smooth-link frame. -/
theorem self_li_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let F := fun (z : ℝ) (η : 𝕋) => ι (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let h₀ := ε / M₀
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m₁ := π₀ (sphereAverage u)
    let b := π₀ ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := m₁ + (0.2 : ℝ) • b
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (F t η), f i.castSucc⟫ : ℝ) ∂σ)
    let A := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let P := fun t : ℝ => m₁ + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Y := fun t => A t - P t
    let L := fun t W => selfLAZeroLow b v W t h₀ S₀
    |h₀| ≤ 0.0203 →
      |(∫ t, L t (A t) ∂ρ) - ∫ t, L t (P t) ∂ρ| ≤
        Real.sqrt (∫ t, ‖Y t‖ ^ 2 ∂ρ) * ((0.54 * p + 0.025) * ‖b‖ + (0.16 * p + 0.13) * ‖v‖) := by
  intro ι a M₀ m S₀ p F ρ ε h₀ π₀ m₁ b v V A P Y L hh
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hs, ht, -⟩ := self_ak_matched_scale α
  have hf : ContinuousOn A (Icc (-1) 1) := (self_sc_profiles hu e f).1
  have hp : ContinuousOn P (Icc (-1) 1) := by unfold P; fun_prop
  obtain ⟨hy, ho⟩ := self_le_mean hu e f
  have h := self_li_four a ha hy b v S₀ hs ht hh ho
  rw [← self_li_split a ha b v h₀ S₀ hs hf hp]
  exact h

end HarmonicMap
