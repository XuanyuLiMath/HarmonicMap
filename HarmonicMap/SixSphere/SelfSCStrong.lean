module

public import HarmonicMap.SixSphere.SelfSCDeviation
public import HarmonicMap.Defs.SelfComparison
public import HarmonicMap.Defs.SelfRadialPair
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfWRRegular
import Mathlib.Tactic.Linarith

/-!
# The two moments in the original strong current

III.5C.3 of `main.tex`. Identify the exact first entry of the strong
comparison using the mean and the contracted first moment.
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


/-- The angular mean and first moment in the linear part of (2B.2). -/
theorem self_sc_strong {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let Z := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m := J (sphereAverage u)
    let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * s t ^ 2) •
      (s t • m + (1 - 1.25 * s t) • b)
    let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • P t +
      (45 * (-1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2)) • b
    let A := fun t => (63.75 * (1 + 0.10 * t ^ 2) * Real.sqrt (s t)) • j + selfPairP b v t
    let L := fun t => -2 * (8.67 + 1.02 * t ^ 2) * ⟪V t, j⟫ +
      (⟪V t, A t⟫ + ⟪G t, E t⟫)
    ContinuousOn V (Icc (-1) 1) ∧
      (selfStrongTerms u e f).1 = -75 * 1.69 * ⟪m, j⟫ + ∫ t, L t ∂ν := by
  intro B a ν s Z J m b V G v j P W E A L
  constructor
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp_continuousOn
      (f := fun t i => V t i) (continuousOn_pi.mpr fun i => ?_)
    let w := Equiv.swap (Fin.last 6) i.castSucc
    have hw : f.reindex w (Fin.last 6) = f i.castSucc := by
      rw [OrthonormalBasis.reindex_apply]
      simp [w]
    have hr := self_wr_regular hu e (f.reindex w)
    dsimp only at hr
    rw [hw] at hr
    exact hr.1
  · let Q := fun t (η : 𝕋) => J (u (Z t η)) - (η : 𝔽)
    let V₀ := fun t => ∫ η, Q t η ∂σ
    let G₀ := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), Q t η⟫ : ℝ) • (η : 𝔽) ∂σ
    let L₀ := fun t => -2 * (8.67 + 1.02 * t ^ 2) * ⟪V₀ t, j⟫ +
      (⟪V₀ t, A t⟫ + ⟪G₀ t, E t⟫)
    change -75 * 1.69 * ⟪m, j⟫ + (∫ t, L₀ t ∂ν) = _
    apply congrArg (-75 * 1.69 * ⟪m, j⟫ + ·)
    apply integral_congr_ae
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
    have h : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hv, hg⟩ := self_sc_deviation hu e f t h
    change V₀ t = V t at hv
    change G₀ t = G t at hg
    unfold L₀ L
    rw [hv, hg]

end HarmonicMap
