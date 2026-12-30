module

public import HarmonicMap.SixSphere.SelfXYThreeMatched
public import HarmonicMap.SixSphere.SelfAWTwoLink
public import HarmonicMap.SixSphere.SelfDeltaWeighted
import Mathlib.Tactic.Linarith

/-!
# The weak average with the angular degree-two and rotation terms

III.4C.2–4 of `main.tex`. Integrating the full degree-two
interaction uses precisely the two radial sources held in (XY3a).
The remaining weak rotation has the shifted coefficient C.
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

private theorem aw_match_collect {J α d d' N L G H A T U R P V : ℝ}
    (hx : J + 2 * α * d - N - L + G ≤ H) (ha : |A| ≤ T + G)
    (hd : d = d') (hp : d' + U = R + P) (hv : P = 1 / 2 * V) :
    J + 2 * α * R - N - L + α * V - T ≤ H + A + 2 * α * U := by
  rw [hd] at hx
  rw [hv] at hp
  linarith only [hx, (neg_le_abs A).trans ha, congrArg (fun t => 2 * α * t) hp]

/-- The matched estimate including both degree-two mixed terms and the rotation shift. -/
theorem self_aw_two_matched {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
    let yw := fun t η => (⟪u (X t η), f (Fin.last 6)⟫ : ℝ)
    let V₂ := fun t => harmonicProj 5 2 (yw t)
    let b₁ := fun t (i : Fin 6) (η : 𝕋) => (⟪u (X t η), f i.castSucc⟫ : ℝ) - (η : 𝔽) i
    let q := fun (n : ℕ) t => ∑ i, degreeStep 5 2 i (harmonicProj 5 n (b₁ t i))
    let L₂ := fun t => (2 : ℝ) • q 1 t
    let L₃ := fun t => (Real.sqrt 3 / 2)⁻¹ • q 3 t
    let K₀ := 54 * ‖S₀‖
    let ψ := harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫)
    let θ := NormedSpace.normalize ψ
    let P₂ := fun t : ℝ => 2 * Real.sqrt (1 - t ^ 2) *
      ((selfAWC (-1) b₀ W₀ (t ^ 2) - α₇ * t * selfAWU (-1) (t ^ 2)) *
        ⟪(1 / 2 : ℝ) • L₂ t, V₂ t⟫ +
       (selfAWC 7 b₀ W₀ (t ^ 2) - α₇ * t * selfAWU 7 (t ^ 2)) *
        ⟪(Real.sqrt 3 / 2) • L₃ t, V₂ t⟫ + K₀ * Y t * ⟪θ, V₂ t⟫)
    let H₂ := fun z : ℝ =>
      let U := (1 / 2 : ℝ) • (V₂ z + V₂ (-z))
      let W := (1 / 2 : ℝ) • (V₂ z - V₂ (-z))
      let S := (1 / 2 : ℝ) • (L₂ z - L₂ (-z))
      let R := (1 / 2 : ℝ) • (L₂ z + L₂ (-z)) - (K₀ / 54) • θ
      let Q := (1 / 2 : ℝ) • (L₃ z + L₃ (-z))
      let T := (1 / 2 : ℝ) • (L₃ z - L₃ (-z))
      let x := z ^ 2
      let r := Real.sqrt (1 - x)
      let M := selfWRSixR b₀ W₀
      let l := α₇ ^ 2
      let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * M + (395 - 76.5 * x) * l * x
      let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * M + (417 - 134.5 * x) * l * x
      1.30 * r * ‖S‖ ^ 2 + 5 * ‖R‖ ^ 2 + 11 * (‖Q‖ ^ 2 + ‖T‖ ^ 2) +
        r * ((qE + 37 * p ^ 2) * ‖U‖ ^ 2 + (qO + 52 * p ^ 2) * ‖W‖ ^ 2)
    let N₂ := fun z => (∫ η, yw z η ^ 2 ∂σ) - Y z ^ 2
    let Nₒ := fun z => (N₂ z - N₂ (-z)) / 4
    let C₂ := fun z : ℝ => selfWRFourC b₀ W₀ (z ^ 2)
    let Rₜ := fun z (η : 𝕋) => P (u (X z η)) - F z • (η : 𝔽)
    let Sₜ := fun z => ∫ η, ⟪(1 / 2 : ℝ) • (Rₜ z η + Rₜ (-z) η),
      (1 / 2 : ℝ) • (Rₜ z η - Rₜ (-z) η)⟫ ∂σ
    let Pₜ := ∫ z, z * (b₀ + 95 * μ₀) * Sₜ z ∂ν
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
      2 * α₇ * Pₜ - (2.625 + 2.15) * N - 0.60 * ‖j‖ ^ 2 +
      α₇ * (∫ z, z * C₂ z * N₂ z ∂ν) - (∫ z, H₂ z ∂ν) ≤
      D₀ + D₁ + T₀ + 6 * (t - s₀) * (∫ z, e₀ z ^ 2 ∂ν) + S₁ -
        75 * d₁ * μ₀ * h₁ + 37 * d₁ / 14 * b₀ * K - 6.25 * h₁ ^ 2 - 27 / 49 * K ^ 2 +
        2 * (∫ z, r z * A₀ z * (1 - H z) * y z ∂ν) - (∫ z, D₂ z * y z ^ 2 ∂ν) +
        (∫ ξ : 𝕊, 2 * 0.10 * y₁ ξ ^ 2 * W₁ ξ ∂μ) + (∫ z, P₂ z ∂ν) +
        2 * α₇ * (∫ z, z * B₀ z * Nₒ z ∂ν) := by
  intro ρ M₀ S₀ p m B a ν r X Ω F Y O M ε h H b P v V l G δJ Λ c N U Z D
    μ₀ b₀ R S w g s₀ t α₇ e₀ y η W d T C D₀ D₁ T₀ Hₒ W₀ A₀ B₀ D₂ τ Q₀ Z₀ S₁ V₁ N₁
    y₁ z₁ k L₁ dk W₁ yw V₂ b₁ q L₂ L₃ K₀ ψ θ P₂ H₂ N₂ Nₒ C₂ Rₜ Sₜ Pₜ
    h₁ K d₁ G₁ hB hr hp he hε
  have hx := self_xy_three_matched hu hF L hL hL' j hs ht ht' hα hA hA' hX h₆ hl hd hv hv'
    hZ hz' hze hw hB hr hp he hε
  have ha := (self_aw_two_link hu.toIsSmoothLink hA).2.2.2.2
  obtain ⟨hrot, hvar⟩ := self_delta_weighted hu.toIsSmoothLink hA
  let J := fun (Q : ℝ → ℝ) => ∫ z, z * (b₀ + 95 * μ₀) *
    (Hₒ z - y z * O z - Q z * Hₒ z) ∂ν
  have hj : J H = J (fun z => 1 - (F z + F (-z)) / 2) := by
    apply congrArg J
    funext z
    unfold H h
    rw [add_comm, sub_add_cancel]
  exact aw_match_collect hx ha hj hrot hvar

end HarmonicMap
