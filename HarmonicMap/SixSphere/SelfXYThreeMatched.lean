module

public import HarmonicMap.SixSphere.SelfWRFourMatched
public import HarmonicMap.SixSphere.SelfWRFiveApplied
public import HarmonicMap.SixSphere.SelfXYOneMatched
public import HarmonicMap.SixSphere.SelfXYThreeRadial
import HarmonicMap.SixSphere.SelfXYThreeJoin
import HarmonicMap.SixSphere.SelfAngularBudget
import HarmonicMap.SixSphere.SelfDiagonal
import HarmonicMap.SixSphere.SelfGPParameters
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The weak average after (AW2)

III.4C.4, (XY3a) in `main.tex`. The angular variance, the
θ sources, the signed displacement and the trace contributions
are kept in the estimate for use in the other modes.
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

/-- The lower bound (XY3a) using the estimates of the matched non-isometric branch. -/
theorem self_xy_three_matched {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (L : 𝔼 →L[ℝ] 𝔼) (hL : L (e (Fin.last 6)) = 0)
    (hL' : ∀ i : Fin 6, L (e i.castSucc) = f i.castSucc) (j : 𝔽)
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
    let v := ⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * ⟪b, f (Fin.last 6)⟫
    let V := 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2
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
    let Hₒ := fun z => (F (-z) - F z) / 2
    let W₀ := 10 * v
    let A₀ := fun z : ℝ => selfWRSixA b₀ W₀ (z ^ 2)
    let B₀ := fun z : ℝ => selfWRFourB b₀ W₀ (z ^ 2)
    let D₂ := fun z : ℝ => selfWRSixD b₀ W₀ (z ^ 2)
    let τ := R / (1 - 1.63 * l)
    let Q₀ := 1 + 7.90 * p ^ 2 + 27 * l
    let Z₀ := 7 * (∫ z, z * Hₒ z ∂ν)
    let Δ := fun z => Hₒ z - y z * O z - H z * Hₒ z
    let P₀ := ∫ z, z * (b₀ + 95 * μ₀) * Δ z ∂ν
    let S₁ := ∫ z, -D₂ z * O z ^ 2 + 2 * α₇ * z * B₀ z * y z * O z +
      2 * r z * Hₒ z * (α₇ * z * selfWRU (z ^ 2) * y z - A₀ z * O z) ∂ν
    let V₁ := ∫ z, (7.90 * p ^ 2 - 1.6 * z ^ 2) * Hₒ z ^ 2 ∂ν
    let N₁ := ∫ z, (Hₒ z - Z₀ * z) ^ 2 ∂ν
    let y₁ := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
    let z₁ := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.1 * z₁ ξ ^ 2
    let L₁ := fun ξ => k ξ • L ξ
    let dk := fun ξ => 6 - 2 * 0.1 + 24 * 0.1 * z₁ ξ ^ 2
    let W₁ := fun ξ => 6.25 * k ξ * ⟪ξ, B j⟫ - ⟪ξ, B j⟫ *
      (3 * gradInner (homExt u) (homExt L₁) ξ - dk ξ * ⟪u ξ, L ξ⟫) -
        ⟪u ξ, conformalField L₁ (B j) ξ⟫
    let A₂ := fun z => y z + selfAWC (-1) b₀ W₀ (z ^ 2) / 108
    let B₂ := fun z => O z - α₇ * z * selfAWU (-1) (z ^ 2) / 108
    let h₁ := 0.69 * b₀ - 3.5 * v
    let K := 0.45 * b₀ + 1.5 * v
    let d₁ : ℝ := 1.69
    let G₁ := 14 * R * (∫ z, (1 - z ^ 2) / selfWRSixW (z ^ 2) * h z ^ 2 ∂ν)
    (0.15 * ‖b‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) -
        1.63 * (firstHarmonicMass u * x (Fin.last 6)) →
    ‖S₀‖ ^ 2 = 6 / (7 * M₀ ^ 2) * ((∑ j : Fin 6, (α j.castSucc - ρ) ^ 2) / 7) →
    p < 1 → 0 ≤ ε → ε < 0.01465 + 0.040 * x (Fin.last 6) →
    0.005 * b₀ ^ 2 + 31 * v ^ 2 + (7.324 - 2.17 * R) * (∫ z, η z ^ 2 ∂ν) +
      13.6 * (1 - τ) * (∫ z, e₀ z ^ 2 ∂ν) +
      (15.375 - 10 / (1 + 5.5 * S)) * (∫ z, e₀ z ^ 2 ∂ν) -
      40 * ε ^ 2 / M - 1.30 * Q₀ * (ε / M) ^ 2 +
      l * (1.47 - 9.15 * l + 4.39 * ε - V - 0.31 * R - 0.13) +
      l * (0.15 + 0.57 * l + 16.5 * ‖sphereAverage u‖ ^ 2) +
      ((∫ z, C z * h z ^ 2 ∂ν) - 1.04 * Q₀ * (∫ z, h z ^ 2 ∂ν) - G₁ +
        V₁ - 24.5 * N₁ - (0.26 + 0.65 * l + 0.06) * Z₀ ^ 2) +
      2 * α₇ * P₀ - (2.625 + 2.15) * N - 0.60 * ‖j‖ ^ 2 +
      (∫ z, 50.61 / 37 * A₂ z ^ 2 + 50.61 / 52 * B₂ z ^ 2 ∂ν) ≤
      D₀ + D₁ + T₀ + 6 * (t - s₀) * (∫ z, e₀ z ^ 2 ∂ν) + S₁ -
        75 * d₁ * μ₀ * h₁ + 37 * d₁ / 14 * b₀ * K - 6.25 * h₁ ^ 2 - 27 / 49 * K ^ 2 +
        2 * (∫ z, r z * A₀ z * (1 - H z) * y z ∂ν) - (∫ z, D₂ z * y z ^ 2 ∂ν) +
        (∫ ξ : 𝕊, 2 * 0.10 * y₁ ξ ^ 2 * W₁ ξ ∂μ) := by
  intro ρ M₀ S₀ p m B a ν r X Ω F Y O M ε h H b P v V l G δJ Λ c N U Z D
    μ₀ b₀ R S w g s₀ t α₇ e₀ y η W d T C D₀ D₁ T₀ Hₒ W₀ A₀ B₀ D₂ τ Q₀ Z₀ Δ P₀ S₁ V₁ N₁
    y₁ z₁ k L₁ dk W₁ A₂ B₂ h₁ K d₁ G₁ hB hr hp he hε
  have hα₂ := self_axis_sq hF hA
  have hp₀ : 0 ≤ p := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (by norm_num)
  have hs₀ : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨-, -, hl'⟩ := self_gp_parameters hu.toIsSmoothLink hF hs₀ hA' hα hα₂ h₆ hl.le
    hv hv' hw.le ‖S₀‖ p rfl hp₀ hp.le hr
  have hR : R ≤ 1 - 1.63 * l := by
    unfold l
    rw [hα₂]
    exact self_wr_four_budget (f (Fin.last 6)) b (sphereAverage u) (f.norm_eq_one _) p _ hB
  have hg := self_wr_four_matched hu hF hs ht ht' hα hA hA' hX h₆ hl hd hv hv'
    hZ hz' hze hw hB hr hp he hε
  obtain ⟨h₀, h₀'⟩ := self_angular_mean he hl hε
  have hf := self_wr_five_applied hu.toIsSmoothLink hA h₀
    (h₀'.le.trans (by norm_num : (0.0203 : ℝ) ≤ 0.021))
    (hR.trans (sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))))
  have hy := self_xy_three_radial hu.toIsSmoothLink hA S hl'
  have hx := self_xy_one_matched hu hA hs hz' L hL hL' j hl hε
  exact self_xy_three_join hg hf hy hx

end HarmonicMap
