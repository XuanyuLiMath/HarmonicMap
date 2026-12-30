module

public import HarmonicMap.SixSphere.SelfGPTwo
public import HarmonicMap.SixSphere.SelfMomentBound
import HarmonicMap.SixSphere.SelfGPParameters
import HarmonicMap.SixSphere.SelfDEColumn
import HarmonicMap.SixSphere.SelfDiagonal
import HarmonicMap.SixSphere.SelfAngularBudget
import Mathlib.Tactic.NormNum

/-!
# (GP2) on the matched branch

III.4A.5–6, `main.tex` lines 13935–14104. Recover the column estimate
and the width bounds from the same singular data used in (G19).
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The weak estimate with the displacement and split budget of (G19). -/
theorem self_gp_matched_with_charge (sharp : Bool) {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) < 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
      0.060 * x (Fin.last 6) < 0.044) :
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let M₀ := 75 * Real.pi / 256
    let S₀ := (Real.sqrt 6 / (7 * M₀)) •
      Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
    let p := 52 * ‖S₀‖ / 6.85
    let m := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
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
    let μ₀ := ⟪sphereAverage u, f (Fin.last 6)⟫
    let b₀ := ⟪b, f (Fin.last 6)⟫
    let R := (0.15 * b₀ ^ 2 + 6.5 * μ₀ ^ 2) / 0.03857
    let S := (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P (sphereAverage u)‖ ^ 2) / 0.03857
    let w := P (sphereAverage u) + (0.2 : ℝ) • P b
    let g := 20 * ‖P b‖ ^ 2 + 280 * ‖w‖ ^ 2
    let s₀ := 12 * ‖P b‖ ^ 2 + 160 * ‖w‖ ^ 2
    let t := (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)) / (1 - m)
    let α₇ := α (Fin.last 6)
    let e₀ := fun z => O z - α₇ * z
    let y := fun z => (Y z + Y (-z)) / 2
    let η := fun z => y z - (μ₀ + 21 / 8 * (z ^ 2 - 1 / 7) * b₀)
    let W := fun z => ∫ η, ⟪conformalField u a (X z η), f (Fin.last 6)⟫ ∂σ
    let d := (37 - 10 * p) * l
    let T := fun z => 50.2 + 13.5 * (1 - z ^ 2) - r z * (39.6812 - 9.8865 * z ^ 2) -
      3.075 * r z + 0.684 * (1 - p ^ 2) * r z
    let C := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - d +
      z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
    let D₀ := (∫ z, selfWRDensity α₇ z (W z) (Y z) ∂ν) + (2 * selfWRSeven / 7 - 1.75) * l
    let D₁ := -D + 2 * α₇ * (∫ z, r z * z * selfWRU (z ^ 2) * H z * O z ∂ν)
    let T₀ := (∫ z, T z * h z ^ 2 ∂ν) + 2 * 9.8865 * (ε / M) * (∫ z, r z * z ^ 2 * h z ∂ν) -
      39.55 * ε ^ 2 / M
    ‖S₀‖ ^ 2 = 6 / (7 * M₀ ^ 2) * ((∑ j : Fin 6, (α j.castSucc - ρ) ^ 2) / 7) →
    p < 1 → 0 ≤ ε → ε < 0.01465 + 0.040 * x (Fin.last 6) →
    (-83.68) * μ₀ ^ 2 + 84.9 / 14 * μ₀ * b₀ + 0.7015 * b₀ ^ 2 + 28.9 * (∫ z, η z ^ 2 ∂ν) -
      2.625 * N + (15 + 15.375 - 10 / (1 + 5.5 * S)) * (∫ z, e₀ z ^ 2 ∂ν) -
      40 * ε ^ 2 / M + (∫ z, C z * h z ^ 2 ∂ν) + l * (1.47 - 9.15 * l + 4.39 * ε - V) +
      l * (0.15 + 0.57 * l + 16.5 * ‖sphereAverage u‖ ^ 2) ≤
        D₀ + D₁ + T₀ + 6 * (t - s₀) * (∫ z, e₀ z ^ 2 ∂ν) := by
  intro ρ M₀ S₀ p m B a ν r X Ω F Y O M ε h H b P q V l G δJ Λ c N U Z D
    μ₀ b₀ R S w g s₀ t α₇ e₀ y η W d T C D₀ D₁ T₀ hr hp he hε
  have hα₂ := self_axis_sq hF hA
  have hp₀ : 0 ≤ p := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (by norm_num)
  have hs₀ : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hm, hm', hl'⟩ := self_gp_parameters hu.toIsSmoothLink hF hs₀ hA' hα hα₂ h₆ hl.le
    hv hv' hw.le ‖S₀‖ p rfl hp₀ hp.le hr
  have hε' := (self_angular_mean he hl hε).2.le.trans (show (0.0203 : ℝ) ≤ 0.021 by norm_num)
  choose T₁ h₁ hT using fun i => (exists_quadraticSplit_evenPart hu.toIsSmoothLink i).2
  have hFL := self_de_column hu hF (lt_trans (by norm_num) hs) ht ht' (hZ.trans (by norm_num))
    hd hz' hze hX h₆ hl.le hv hv' hw.le hT
  refine self_gp_two_with_charge sharp hu.toIsSmoothLink hu.harmonic hA
    hp₀ hp.le hm hm' hl' he hε' ?_
  rw [hα₂]
  exact hFL

/-- The weak estimate with the displacement and split budget of (G19). -/
theorem self_gp_matched {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) < 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
      0.060 * x (Fin.last 6) < 0.044) :
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let M₀ := 75 * Real.pi / 256
    let S₀ := (Real.sqrt 6 / (7 * M₀)) •
      Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
    let p := 52 * ‖S₀‖ / 6.85
    let m := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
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
    let μ₀ := ⟪sphereAverage u, f (Fin.last 6)⟫
    let b₀ := ⟪b, f (Fin.last 6)⟫
    let R := (0.15 * b₀ ^ 2 + 6.5 * μ₀ ^ 2) / 0.03857
    let S := (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P (sphereAverage u)‖ ^ 2) / 0.03857
    let w := P (sphereAverage u) + (0.2 : ℝ) • P b
    let g := 20 * ‖P b‖ ^ 2 + 280 * ‖w‖ ^ 2
    let s₀ := 12 * ‖P b‖ ^ 2 + 160 * ‖w‖ ^ 2
    let t := (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)) / (1 - m)
    let α₇ := α (Fin.last 6)
    let e₀ := fun z => O z - α₇ * z
    let y := fun z => (Y z + Y (-z)) / 2
    let η := fun z => y z - (μ₀ + 21 / 8 * (z ^ 2 - 1 / 7) * b₀)
    let W := fun z => ∫ η, ⟪conformalField u a (X z η), f (Fin.last 6)⟫ ∂σ
    let d := (37 - 10 * p) * l
    let T := fun z => 50.2 + 13.5 * (1 - z ^ 2) - r z * (39.6812 - 9.8865 * z ^ 2) -
      3.075 * r z + 0.684 * (1 - p ^ 2) * r z
    let C := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - d +
      z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
    let D₀ := (∫ z, selfWRDensity α₇ z (W z) (Y z) ∂ν) + (2 * selfWRSeven / 7 - 1.75) * l
    let D₁ := -D + 2 * α₇ * (∫ z, r z * z * selfWRU (z ^ 2) * H z * O z ∂ν)
    let T₀ := (∫ z, T z * h z ^ 2 ∂ν) + 2 * 9.8865 * (ε / M) * (∫ z, r z * z ^ 2 * h z ∂ν) -
      39.55 * ε ^ 2 / M
    ‖S₀‖ ^ 2 = 6 / (7 * M₀ ^ 2) * ((∑ j : Fin 6, (α j.castSucc - ρ) ^ 2) / 7) →
    p < 1 → 0 ≤ ε → ε < 0.01465 + 0.040 * x (Fin.last 6) →
    (-83.68) * μ₀ ^ 2 + 84.9 / 14 * μ₀ * b₀ + 0.7015 * b₀ ^ 2 + 28.9 * (∫ z, η z ^ 2 ∂ν) -
      2.625 * N + (15 + 15.375 - 10 / (1 + 5.5 * S)) * (∫ z, e₀ z ^ 2 ∂ν) -
      40 * ε ^ 2 / M + (∫ z, C z * h z ^ 2 ∂ν) + l * (1.47 - 9.15 * l + 4.39 * ε - V) +
      l * (0.15 + 0.57 * l + 16.5 * ‖sphereAverage u‖ ^ 2) ≤
        D₀ + D₁ + T₀ + 6 * (t - s₀) * (∫ z, e₀ z ^ 2 ∂ν) := by
  exact self_gp_matched_with_charge false hu hF hs ht ht' hα hA hA' hX h₆ hl hd hv hv' hZ hz' hze hw

end HarmonicMap
