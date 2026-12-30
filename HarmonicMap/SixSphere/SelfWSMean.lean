module

public import HarmonicMap.SixSphere.SelfXOMatched
import Mathlib.Tactic.Ring

/-!
# The average terms in the strong comparison

III.4G.4, (XO) and (4G.2) of `main.tex`. Express the weak
costs in the actual mean and place the signed interaction
inside the height integral as in (4C.5).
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

/-- The matched average bound with the same weak costs as in the degree-two comparison. -/
theorem self_ws_mean {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {α : Fin 7 → ℝ}
    (hA₀ : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hα₀ : ∀ i, 0 ≤ α i) (hα : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.226) (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    (r p : ℝ) (hp : p = 52 * r / 6.85) (hp₀ : 0 ≤ p) (hp' : p ≤ 1)
    (hr : let m := (∑ j : Fin 6, α j.castSucc) / 6
          r ^ 2 = 6 / (7 * (75 * Real.pi / 256) ^ 2) *
            ((∑ j : Fin 6, (α j.castSucc - m) ^ 2) / 7)) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let p₀ := fun z η => P (u (X z η))
    let α₇ := α (Fin.last 6)
    let F := fun z => ∫ η, p₀ z η ∂σ
    let y := fun z => ∫ η, ⟪u (X z η), f (Fin.last 6)⟫ ∂σ
    let B₂ := (14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let m := P (sphereAverage u)
    let b := P B₂
    let β := (⟪B₂, f (Fin.last 6)⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let U := fun z => (2 : ℝ)⁻¹ • (F z + F (-z))
    let V := fun z => (2 : ℝ)⁻¹ • (F z - F (-z))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let μy := Y / 10 - 0.2 * β
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let D := fun z : ℝ => (1 - z ^ 2)⁻¹ - 1.45
    let Uv := h * μy + K * β / 14
    let Ub := (21 / 8 * h * β + K * (μy + β)) / 14 - Uv / 5
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let η := fun z => U z - (D z • b + v)
    let Δ := ∫ z, (1 - z ^ 2) * ‖η z‖ ^ 2 ∂ν
    let R := selfWRSixR β Y
    let g := fun z => U z - ((2.625 * z ^ 2 - 0.575) • b + v)
    let N := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let o := ∫ z, selfZonal 3 z • V z ∂ν
    let μ₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
    let v₀ := μ₀ + 0.2 * β
    let M := β + 95 * μ₀
    let ρ := 1 - 1.63 * α₇ ^ 2
    let R' := (0.15 * β ^ 2 + 6.5 * μ₀ ^ 2) / 0.03857
    let τ' := R' / ρ
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (ρ - R))
    let ηy := fun z => (y z + y (-z)) / 2 - (μ₀ + 21 / 8 * (z ^ 2 - 1 / 7) * β)
    let e₀ := fun z => (y z - y (-z)) / 2 - α₇ * z
    let G := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let l := firstHarmonicMass u * x (Fin.last 6)
    (1.049 + 1.30 * l) * ((0.15 * ‖B₂‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1 →
    R < ρ ∧ 0 ≤ χ ∧ χ ≤ 1 ∧ 2.6 * χ ≤ selfXOQ G + 0.27 ∧
      (0.08 ≤ G → 2.6 * χ ≤ selfXOQ G) ∧
    62.5 * α₇ ^ 2 / 14 * ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ -
      62.5 * ⟪Ub • b + Uv • v, j⟫ - α₇ ^ 2 * R / (693 * 0.84) * (3.1 * ‖b‖ + 255 * ‖v‖) ^ 2 -
      6 * Δ - 0.152 * R ^ 2 * ‖j‖ ^ 2 - 0.30 * χ * ‖b‖ ^ 2 -
      (2.2 * χ + 15.25 * α₇ ^ 2 * R) * (∫ z, ‖g z‖ ^ 2 ∂ν) -
      (2.6 * χ + 0.09) * (∫ z, ‖V z‖ ^ 2 ∂ν) - 2 * (∫ z, z ^ 2 * ‖V z‖ ^ 2 ∂ν) -
      (0.84 + 0.38 * N) * ‖o‖ ^ 2 ≤
      (∫ z, 62.5 * (α₇ * z - w z) * y z * ⟪F z, j⟫ ∂ν) +
      2 * α₇ * M * (∫ z, z * ⟪U z, V z⟫ ∂ν) + 14 * v₀ ^ 2 +
      (7.324 - 2.17 * R') * (∫ z, ηy z ^ 2 ∂ν) + 13.6 * (1 - τ') * (∫ z, e₀ z ^ 2 ∂ν) := by
  intro B a P X p₀ α₇ F y B₂ m b β Y U V ν μy h K w D Uv Ub v j η Δ R g N o μ₀ v₀ M ρ
    R' τ' χ ηy e₀ G l h₃
  obtain ⟨hR, hc, hc', hq, hq', hmean⟩ :=
    self_xo_matched hu hF f hA₀ hA hα₀ hα hs ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw
      r p hp hp₀ hp' hr h₃
  refine ⟨hR, hc, hc', hq, hq', hmean.trans_eq ?_⟩
  have hJ : (∫ z, 62.5 * (α₇ * z - w z) * y z * ⟪F z, j⟫ ∂ν) =
      62.5 * (∫ z, (α₇ * z - w z) * y z * ⟪F z, j⟫ ∂ν) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [mul_assoc])
  have hv₀ : v₀ = Y / 10 := by unfold v₀ μ₀ Y; ring
  have hμ : μ₀ = μy := by unfold μ₀ μy Y; ring
  have hR' : R' = R := by unfold R' R selfWRSixR; rw [hμ]
  unfold M τ' ηy
  rw [hJ, hv₀, hR', hμ]

end HarmonicMap
