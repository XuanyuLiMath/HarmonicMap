module

public import HarmonicMap.Defs.SelfWJ
public import HarmonicMap.SixSphere.SelfAWThreeRadial
public import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfWDTailContinuous
import Mathlib.Tactic.FunProp

/-!
# Integrability of the remaining angular series

III.4E.4 of `main.tex`. Remove the first pairing from the adjacent
series. The mass in degrees five and above extends continuously to
both poles, as does the separate degree-four term.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The adjacent pairing and the higher-degree mass in the link estimate are integrable. -/
theorem self_wd_series_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (m b : 𝔽) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let v := m + (0.2 : ℝ) • b
    let J := fun t => selfWJCoeffB (ρ t) • b + selfWJCoeffV (ρ t) • v
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let T := fun t => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J t⟫ * y t η ^ 2 ∂σ) -
      ⟪sphereMul 5 (J t) (V 0 t), V 1 t⟫
    let H := fun t => (27.5 + 34 * τ) * ‖V 4 t‖ ^ 2 +
      (45 + 34 * τ) * (∑' i, ‖V (i + 5) t‖ ^ 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable T ν ∧ Integrable H ν := by
  intro I a a' ρ y v J τ V T H ν
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hy := (self_aw_coordinates hu e f).1
  have hv (n : ℕ) : ContinuousOn (V n) (Icc (-1) 1) := (self_aw_projection hu e a' n).1
  have hr : Continuous ρ := by unfold ρ; fun_prop
  have hB : Continuous selfWJCoeffB := by unfold selfWJCoeffB selfWJD; fun_prop
  have hV : Continuous selfWJCoeffV := by unfold selfWJCoeffV selfWJD; fun_prop
  have hJ : Continuous J :=
    ((hB.comp hr).smul (continuous_const (y := b))).add ((hV.comp hr).smul continuous_const)
  obtain ⟨hi, it, -⟩ := self_aw_three_radial a ha hy hv hJ.continuousOn
  have h₄ : ContinuousOn (fun t => ‖V 4 t‖ ^ 2) (Icc (-1) 1) := (hv 4).norm.pow 2
  have h₅ := self_wd_tail_continuous hy hv 4
  exact ⟨it.sub (hi 0), ((self_pair_integrable a ha h₄).const_mul (27.5 + 34 * τ)).add
    ((self_pair_integrable a ha h₅).const_mul (45 + 34 * τ))⟩

end HarmonicMap
