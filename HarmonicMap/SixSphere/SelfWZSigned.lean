module

public import HarmonicMap.SixSphere.SelfWZRawIntegral
public import HarmonicMap.SixSphere.SelfWZAdjacent
public import HarmonicMap.SixSphere.SelfWZFive
import Mathlib.Tactic.Linarith

/-!
# Returning the adjacent and same-degree terms

III.4G.4 of `main.tex`. Reinsert the degree-zero adjacent term and the
high part of the equal-degree pairing in (4C.5).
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

private theorem wz_signed_sum {T N K U V Y J O Z X : ℝ}
    (h₁ : T = N + K + U) (h₂ : V - Y = N + J) (h₃ : O = Z + K + U + X) :
    T + J = (V - Y) + (O - Z - X) := by
  linarith only [h₁, h₂, h₃]

/-- Identity with the two full sphere integrals in (XY). -/
theorem self_wz_signed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : ℝ)
    (Tₛ : 𝔼 →L[ℝ] 𝔼) (ht : ∀ i : Fin 6, Tₛ (e i.castSucc) = f i.castSucc)
    (hT : Tₛ (e (Fin.last 6)) = 0) :
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let m := π₀ (sphereAverage u)
    let b := π₀ B₀
    let v := m + (0.2 : ℝ) • b
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let d := fun z : ℝ => 37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K - (3.5 + 7 * Λ) * α * z
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => y z η)
    let y₀ := fun z => ∫ η : 𝕋, y z η ∂σ
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let T := fun z => y₀ z * ⟪V z, X (J z)⟫ +
      (62.5 * (α * z - w z) * ⟪V z, X j⟫ + 2 * r z * d z * ⟪X j, V z⟫)
    let U := fun z => 62.5 * (α * z - w z) * ⟪V z, ∑ i, (j i : ℝ) • B 1 i z⟫
    let a' := f (Fin.last 6)
    let w₀ := fun ξ => (⟪u ξ, a'⟫ : ℝ)
    let V₀ := fun i z => harmonicProj 5 i (fun η : 𝕋 => y z η)
    let J₁ := fun z => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J z⟫ * y z η ^ 2 ∂σ) -
      ⟪sphereMul 5 (J z) (V₀ 0 z), V z⟫
    let c := fun z => 62.5 * (α * z - w z)
    let Jh := fun z => ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η : 𝕋 => p₀ z η i)
    let Kh := fun z => c z * (∫ η : 𝕋, (y z η - y₀ z) * ⟪p₀ z η, j⟫ ∂σ)
    let Kh₀ := fun z => Kh z - c z * ⟪V₀ 1 z, Jh z⟫
    let x₀ := fun t : ℝ => t ^ 2
    let sr := fun t => 1 - x₀ t
    let q₀ := fun t => x₀ t - 1 / 7
    let Pq₀ := fun t => m + (21 / 8 * q₀ t) • b
    let W₀ := fun t => (30.15375 - 3.2385 * sr t - 0.14025 * (sr t) ^ 2) •
      (sr t • m + (1 - 1.25 * sr t) • b)
    let E₀ := fun t => (2 : ℝ) • W₀ t + (62.4 : ℝ) • Pq₀ t +
      (45 * (-1 + 9.4 * x₀ t - 7.2 * x₀ t ^ 2)) • b
    let Mr := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
    let L₀ := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
    let dr := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
    let Pr := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
    let J₀ := fun t => E₀ t - (10 : ℝ) • dr t + Pr t - Mr t • j + L₀ t • j
    let Qj := fun z (η : 𝕋) => p₀ z η - (η : 𝔽)
    let Nj := fun z η => ‖Qj z η‖ ^ 2 + y z η ^ 2
    let Wj := fun z (η : 𝕋) => (⟪(η : 𝔽), J₀ z⟫ : ℝ)
    let Hj := fun z => ∫ η, 1 / 2 * Wj z η * Nj z η ∂σ
    let Sj := fun z => ∫ η, 1 / 2 * Wj z η * ‖Qj z η‖ ^ 2 ∂σ
    let Zf := fun ξ : 𝔼 => (⟪ξ, n⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, Tₛ (G j)⟫ : ℝ)
    let kf := fun ξ => 1 + 0.10 * Zf ξ ^ 2
    let u₁ := fun ξ => kf ξ • Tₛ ξ
    let dk := fun ξ => 6 - 2 * 0.10 + 24 * 0.10 * Zf ξ ^ 2
    let Wf := fun ξ => 6.25 * kf ξ * ⟪ξ, G j⟫ - ⟪ξ, G j⟫ *
      (3 * gradInner (homExt u) (homExt u₁) ξ - dk ξ * ⟪u ξ, Tₛ ξ⟫) -
        ⟪u ξ, conformalField u₁ (G j) ξ⟫
    let Rf := fun ξ => 2 * 0.10 * w₀ ξ ^ 2 * Wf ξ
    let Af := fun ξ => c (Zf ξ) * w₀ ξ * τ ξ + 2 * ⟪ξ, G j⟫ * w₀ ξ * d (Zf ξ)
    let F := fun z => ∫ η : 𝕋, p₀ z η ∂σ
    let Jf := fun z => c z * y₀ z * ⟪F z, j⟫
    Integrable T ν → Integrable U ν → Integrable Kh₀ ν →
    ((∫ z, T z ∂ν) + (∫ z, U z ∂ν) + ∫ z, Kh₀ z ∂ν) + (∫ z, J₁ z ∂ν) =
      ((∫ z, Hj z ∂ν) - ∫ z, Sj z ∂ν) +
      ((∫ ξ : 𝕊, Af ξ + Rf ξ ∂μ) - (∫ z, Jf z ∂ν) - ∫ ξ : 𝕊, Rf ξ ∂μ) := by
  intro n B₀ π₀ β Y m b v G ν r h K Λ w d j J X u₀ y V y₀ p₀ B T U a' w₀ V₀ J₁ c Jh Kh Kh₀ x₀
    sr q₀ Pq₀ W₀ E₀ Mr L₀ dr Pr J₀ Qj Nj Wj Hj Sj Zf τ kf u₁ dk Wf Rf Af F Jf iT iU ik
  obtain ⟨-, -, iA, -, hj⟩ := self_wz_adjacent hu e f
  obtain ⟨-, iK, iL, -, hf⟩ := self_wz_five hu e f Tₛ ht hT j α
  exact wz_signed_sum (self_wz_raw_integral hu e f b m β Y α iT iU ik iA iK iL) hj hf

end HarmonicMap
