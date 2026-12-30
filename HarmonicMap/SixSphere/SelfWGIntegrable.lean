module

public import HarmonicMap.SixSphere.SelfWGSlice
public import HarmonicMap.SixSphere.SelfWGContinuous
public import HarmonicMap.SixSphere.SelfWHOneIntegrable
public import HarmonicMap.SixSphere.SelfWHFees
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Integrability of all seven first-mode expressions

III.4G.1–3 of `main.tex`. The even lower potential has a reciprocal weight,
controlled by the integrability result from (WH4).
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

/-- Integrability of both sides of the remaining weak estimate. -/
theorem self_wg_integrable (n : 𝔼) (hn : ‖n‖ = 1) (m b : 𝔽) (β Y α p t : ℝ)
    {B : Fin 6 → ℝ → 𝓗} {V E O : ℝ → 𝓗} {e f : ℝ → ℝ}
    (hb : ∀ i, ContinuousOn (B i) (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (he : ContinuousOn E (Icc (-1) 1)) (ho : ContinuousOn O (Icc (-1) 1))
    (he₀ : ContinuousOn e (Icc (-1) 1)) (hf : ContinuousOn f (Icc (-1) 1)) :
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
    Integrable M ν ∧ Integrable K ν ∧ Integrable I ν ∧ Integrable U ν ∧
      Integrable F ν ∧ Integrable C ν ∧ Integrable D ν := by
  intro ν v g s j P R L W A r w J X M K I U F C D
  obtain ⟨iu, id⟩ := self_wg_continuous n hn B V j β Y α hb hv
  have hs : 0 ≤ s := by unfold s; positivity
  have hΦ := (self_wh_one_integrable n hn he he).2.1
  have iF := (self_wh_fees n hn A t hs (he.norm.pow 2) (ho.norm.pow 2) hΦ).2.1
  have cr : Continuous r := by unfold r; fun_prop
  have cj : Continuous (fun z => X (J z)) := by
    have eq : (fun z => X (J z)) =
        fun z => selfWJCoeffB (r z) • X b + selfWJCoeffV (r z) • X v := by
      funext z
      exact self_wg_linear_add b v _ _
    rw [eq]
    unfold selfWJCoeffB selfWJCoeffV selfWJD
    fun_prop
  refine ⟨self_pair_integrable n hn ?_, self_pair_integrable n hn ?_,
    self_pair_integrable n hn ?_, iu, iF, self_pair_integrable n hn ?_, id⟩
  · unfold M
    fun_prop
  · unfold K selfWHTenD selfWHTenK
    simp only [Bool.false_eq_true, ite_false, ite_true]
    fun_prop
  · exact (he₀.mul (he.inner cj.continuousOn)).add (hf.mul (ho.inner cj.continuousOn))
  · unfold C
    fun_prop

end HarmonicMap
