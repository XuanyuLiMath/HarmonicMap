module

public import HarmonicMap.SixSphere.SelfWHConformal
public import HarmonicMap.SixSphere.SelfGPVariance
import HarmonicMap.SixSphere.SelfGPWeak
import HarmonicMap.SixSphere.SelfGPScalar
import Mathlib.Tactic.Ring

/-!
# Subtraction from the conformal and weak pieces

III.4A.5, `main.tex` lines 13976–13986. Apply the conformal estimate
and (FL4) with the same last squared singular value. The remaining
weak angular variance has cost at most 2.625.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The full weak cost after the even signed projection and the variance bound. -/
theorem self_gp_cost_with_charge (sharp : Bool) {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let Y := fun t => ∫ η, ⟪u (X t η), f (Fin.last 6)⟫ ∂σ
    let O := fun t => (Y t - Y (-t)) / 2
    let M := 75 * Real.pi / 256
    let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
    let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
    let H := fun t => ε / M + h t
    let J := ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * (1 - H t) ∂ν
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let q := selfWHCharge sharp ⟪sphereAverage u, f (Fin.last 6)⟫ ⟪b, f (Fin.last 6)⟫
    let V := 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 + q
    let l := α (Fin.last 6) ^ 2
    let G := ∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂μ
    let δJ : ℝ := 9 / 4
    let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
    let c := Λ ^ 2 / (1.1 * δJ)
    let N := ∫ t, (∫ η, (⟪u (X t η), f (Fin.last 6)⟫ - Y t) ^ 2 ∂σ) ∂ν
    let U := ∫ ξ, ⟪u ξ, f (Fin.last 6)⟫ ^ 2 ∂μ
    let Z := ∫ ξ, (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ^ 2 ∂μ
    let D := l * (c * G + 5 * U + 26.25 * Z)
    l ≤ 0.10 →
    c * (1 / 7 + (linkEnergy u - 6) / 2 + 5 * l / 7) +
      12.5 * (1 - firstHarmonicMass u) + (5 / 7 + 1.25) * l <
        1.953 + 4.22 * l - 16.5 * ‖sphereAverage u‖ ^ 2 →
    D ≤ l * (1.953 + 4.22 * l - 16.5 * ‖sphereAverage u‖ ^ 2 + V - 1.25 * l) + 2.625 * N +
      26.25 * l * (∫ z, (z * O z) ^ 2 ∂ν) - (55 * c) * l / (32 / 11011) * J ^ 2 := by
  intro B a ν r X Ω F Y O M ε h H J b P q V l G δJ Λ c N U Z D hl hF
  let p := fun t => (Y t + Y (-t)) / 2
  have hN : 0 ≤ N := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hC : c * G + 26.25 * (∫ t, (t * p t) ^ 2 ∂ν) ≤
      c * (1 / 7 + (linkEnergy u - 6) / 2 + 5 * l / 7) +
      (7.5 * (1 - firstHarmonicMass u) + V - 55 * c / (32 / 11011) * J ^ 2) := by
    have he (t : ℝ) : 1 - H t = (F t + F (-t)) / 2 := by unfold H h; ring
    unfold J V
    simp_rw [he]
    rw [← add_assoc (7.5 * (1 - firstHarmonicMass u))]
    exact self_wh_conformal_with_charge sharp hu hharm hA
  exact self_gp_subtraction (sq_nonneg _) hl hN (self_gp_weak hu hA) (self_gp_variance hu e f)
    hC hF.le

/-- The full weak cost after the even signed projection and the variance bound. -/
theorem self_gp_cost {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let Y := fun t => ∫ η, ⟪u (X t η), f (Fin.last 6)⟫ ∂σ
    let O := fun t => (Y t - Y (-t)) / 2
    let M := 75 * Real.pi / 256
    let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
    let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
    let H := fun t => ε / M + h t
    let J := ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * (1 - H t) ∂ν
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let v := ⟪sphereAverage u, f (Fin.last 6)⟫ + ⟪b, f (Fin.last 6)⟫ / 5
    let V := 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 + 29 * v ^ 2
    let l := α (Fin.last 6) ^ 2
    let G := ∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂μ
    let δJ : ℝ := 9 / 4
    let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
    let c := Λ ^ 2 / (1.1 * δJ)
    let N := ∫ t, (∫ η, (⟪u (X t η), f (Fin.last 6)⟫ - Y t) ^ 2 ∂σ) ∂ν
    let U := ∫ ξ, ⟪u ξ, f (Fin.last 6)⟫ ^ 2 ∂μ
    let Z := ∫ ξ, (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ^ 2 ∂μ
    let D := l * (c * G + 5 * U + 26.25 * Z)
    l ≤ 0.10 →
    c * (1 / 7 + (linkEnergy u - 6) / 2 + 5 * l / 7) +
      12.5 * (1 - firstHarmonicMass u) + (5 / 7 + 1.25) * l <
        1.953 + 4.22 * l - 16.5 * ‖sphereAverage u‖ ^ 2 →
    D ≤ l * (1.953 + 4.22 * l - 16.5 * ‖sphereAverage u‖ ^ 2 + V - 1.25 * l) + 2.625 * N +
      26.25 * l * (∫ z, (z * O z) ^ 2 ∂ν) - (55 * c) * l / (32 / 11011) * J ^ 2 := by
  exact self_gp_cost_with_charge false hu hharm hA

end HarmonicMap
