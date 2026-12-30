module

public import HarmonicMap.SixSphere.SelfAWThreeAdjacent
public import HarmonicMap.Defs.RoundHarmonics
import HarmonicMap.SixSphere.SelfAdjacentProfile
import Mathlib.Tactic.FunProp

/-!
# The weak adjacent series with the prescribed moment field

III.2B.3 and III.4C.2, `main.tex` lines 11090–11151 and 14709–14715.
Use the continuous polynomial extension of the strong profile in (2B.2)
to obtain the second term of (4C.3).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Subtracting the strong contribution leaves the adjacent weak series for J. -/
theorem self_aw_three_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    Integrable H ν ∧ Integrable S ν ∧ (∀ n, Integrable (A n) ν) ∧
      HasSum (fun n => ∫ z, A n z ∂ν) ((∫ z, H z ∂ν) - ∫ z, S z ∂ν) := by
  intro B a P₀ b m v j x s q Pq W E r M L d P J
  have he : Continuous E := (self_adjacent_profile m b).1
  have hj : Continuous J := by
    unfold J d P M L r
    fun_prop
  exact self_aw_three_adjacent hu e f hj.continuousOn

end HarmonicMap
