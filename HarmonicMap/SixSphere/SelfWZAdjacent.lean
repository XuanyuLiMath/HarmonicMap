module

public import HarmonicMap.SixSphere.SelfAWThreeMatched
public import HarmonicMap.SixSphere.SelfWJExpansion
import HarmonicMap.SixSphere.SelfAdjacentProfile
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Isolating the zeroth adjacent pairing

III.4G.4 of `main.tex`. The two sums in (4C.3) have the same weak
adjacent series. Its zeroth term uses the original multiplier, while
the remaining integral uses the two moment coefficients of (WJ).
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

/-- The weak displacement pairing splits into the mean term and the integral in (WJ). -/
theorem self_wz_adjacent {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P₀ := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := P₀ ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let m := P₀ (sphereAverage u)
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let q := fun t => x t - 1 / 7
    let Pq := fun t => m + (21 / 8 * q t) • b
    let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) •
      (s t • m + (1 - 1.25 * s t) • b)
    let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • Pq t +
      (45 * (-1 + 9.4 * x t - 7.2 * x t ^ 2)) • b
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
    let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
    let d := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
    let P := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
    let J := fun t => E t - (10 : ℝ) • d t + P t - M t • j + L t • j
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let p := fun z η => P₀ (u (X z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Q := fun z (η : 𝕋) => p z η - (η : 𝔽)
    let N := fun z η => ‖Q z η‖ ^ 2 + y z η ^ 2
    let W₀ := fun z (η : 𝕋) => (⟪(η : 𝔽), J z⟫ : ℝ)
    let H := fun z => ∫ η, 1 / 2 * W₀ z η * N z η ∂σ
    let S := fun z => ∫ η, 1 / 2 * W₀ z η * ‖Q z η‖ ^ 2 ∂σ
    let V := fun n z => harmonicProj 5 n (y z)
    let A := fun n z => ⟪sphereMul 5 (J z) (V n z), V (n + 1) z⟫
    let J' := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let T := fun z => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J' z⟫ * y z η ^ 2 ∂σ) -
      ⟪sphereMul 5 (J' z) (V 0 z), V 1 z⟫
    Integrable H ν ∧ Integrable S ν ∧ Integrable (A 0) ν ∧ Integrable T ν ∧
      (∫ z, H z ∂ν) - (∫ z, S z ∂ν) = (∫ z, A 0 z ∂ν) + ∫ z, T z ∂ν := by
  intro B a P₀ b m v j x s q Pq W E r M L d P J X y p ν Q N W₀ H S V A J' T
  obtain ⟨iH, iS, iA, hs⟩ := self_aw_three_matched hu e f
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have he : Continuous E := (self_adjacent_profile m b).1
  have hj : Continuous J := by
    unfold J d P M L r
    fun_prop
  have hv (n : ℕ) : ContinuousOn (V n) (Icc (-1) 1) :=
    (self_aw_projection hu e (f (Fin.last 6)) n).1
  let U := fun z => 1 / 2 * ∫ η : 𝕋, ⟪(η : 𝔽), J z⟫ * y z η ^ 2 ∂σ
  obtain ⟨-, iU, hu'⟩ := self_aw_three_radial a ha (y := y) (self_aw_coordinates hu e f).1
    hv hj.continuousOn
  change Integrable U ν at iU
  have hsum : (∫ z, H z ∂ν) - (∫ z, S z ∂ν) = ∫ z, U z ∂ν := hs.unique hu'
  have ht : (fun z => U z - A 0 z) =ᵐ[ν] T := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
    have hJ : J z = J' z := self_wj_expansion m b z hz'
    unfold U A T
    rw [hJ]
  have i₀ : Integrable (A 0) ν := iA 0
  refine ⟨iH, iS, i₀, (iU.sub i₀).congr ht, ?_⟩
  rw [hsum, ← integral_congr_ae ht, integral_sub iU i₀, add_sub_cancel]

end HarmonicMap
