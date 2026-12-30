module

public import HarmonicMap.SixSphere.SelfWHProjection
public import HarmonicMap.SixSphere.SelfWHIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The conformal estimate in the matched frame

III.4A.4–5, `main.tex` lines 13839–13986. Eliminate the spectral
series by (4A.2) and specialize (4A.3) to the coefficient from (W7).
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

private theorem wh_insert {c G K U T X R : ℝ} (hg : G = K + 20 * U - 5 / 2 * T)
    (h : c * (20 * U - 2.5 * T) + 26.25 * X ≤ R) :
    c * G + 26.25 * X ≤ c * K + R := by
  rw [hg]
  linarith only [h]

/-- Conformal and even weak terms with the signed fourth-degree credit. -/
theorem self_wh_conformal_with_charge (sharp : Bool) {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let p := fun t => (Y t + Y (-t)) / 2
    let J := ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * ((F t + F (-t)) / 2) ∂ν
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let q := selfWHCharge sharp ⟪sphereAverage u, f (Fin.last 6)⟫ ⟪b, f (Fin.last 6)⟫
    let l := α (Fin.last 6) ^ 2
    let G := ∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂μ
    let δJ : ℝ := 9 / 4
    let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
    let c := Λ ^ 2 / (1.1 * δJ)
    c * G + 26.25 * (∫ t, (t * p t) ^ 2 ∂ν) ≤
      c * (1 / 7 + (linkEnergy u - 6) / 2 + 5 * l / 7) +
        (7.5 * (1 - firstHarmonicMass u) + 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 +
          q - 55 * c / (32 / 11011) * J ^ 2) := by
  intro B a ν r X Ω F Y p J b P q l G δJ Λ c
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hl : ‖firstHarmonic u a‖ ^ 2 = l := by
    unfold a l
    rw [hA, norm_smul, f.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
  have hc : 4.97 ≤ c ∧ c ≤ 4.971 := by norm_num [c, Λ, δJ]
  have hg := (self_wh_identity hu hharm ha).2
  rw [hl] at hg
  exact wh_insert hg (self_wh_projection_with_charge sharp hu e f hc.1 hc.2)

/-- Conformal and even weak terms with the signed fourth-degree credit. -/
theorem self_wh_conformal {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let p := fun t => (Y t + Y (-t)) / 2
    let J := ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * ((F t + F (-t)) / 2) ∂ν
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let v := ⟪sphereAverage u, f (Fin.last 6)⟫ + ⟪b, f (Fin.last 6)⟫ / 5
    let l := α (Fin.last 6) ^ 2
    let G := ∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂μ
    let δJ : ℝ := 9 / 4
    let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
    let c := Λ ^ 2 / (1.1 * δJ)
    c * G + 26.25 * (∫ t, (t * p t) ^ 2 ∂ν) ≤
      c * (1 / 7 + (linkEnergy u - 6) / 2 + 5 * l / 7) +
        (7.5 * (1 - firstHarmonicMass u) + 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 +
          29 * v ^ 2 - 55 * c / (32 / 11011) * J ^ 2) := by
  exact self_wh_conformal_with_charge false hu hharm hA

end HarmonicMap
