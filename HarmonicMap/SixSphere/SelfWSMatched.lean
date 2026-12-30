module

public import HarmonicMap.Defs.SelfWSBalance
public import HarmonicMap.SixSphere.SelfAWTwoMatched
public import HarmonicMap.SixSphere.SelfWZTotal
public import HarmonicMap.SixSphere.SelfWSMean
public import HarmonicMap.SixSphere.SelfWSVariance
public import HarmonicMap.SixSphere.SelfWSRotation
public import HarmonicMap.SixSphere.SelfWSRemainder
public import HarmonicMap.SixSphere.SelfWSCollect
import Mathlib.Tactic.Positivity

/-!
# Retained terms after the weak comparison

III.4G.4 of `main.tex`. Use (XY3a) with the reserved degree-two terms,
(XO), and the full comparison of positive weak angular degrees.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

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

/-- The strong terms of (4G.1) and (4G.2) with the original comparison on the right. -/
theorem self_ws_matched {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x d₀ : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (Lₛ : 𝔼 →L[ℝ] 𝔼) (hL : Lₛ (e (Fin.last 6)) = 0)
    (hL' : ∀ i : Fin 6, Lₛ (e i.castSucc) = f i.castSucc)
    (hd₀' : ∀ i, d₀ i ^ 2 = firstHarmonicMass u * x i)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = d₀ i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) < 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
      0.060 * x (Fin.last 6) < 0.044)
    {S : 𝓛 →ₗᵢ[ℝ] 𝓛} (hS : Function.Involutive S)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, S φ = φ)
    (hM : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ)) :
    let δ := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let α := d₀ (Fin.last 6)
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
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let y₀ := fun z => ∫ η : 𝕋, y z η ∂σ
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let R := selfWRSixR β Y
    let L := 10 * α ^ 2
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let t := A / (1 - δ)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let C := fun i (z : ℝ) => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let s₀ := fun z : ℝ => 1 - z ^ 2
    let Bc := fun z => selfWRBc + 1.14 * s₀ z
    let Ac := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let Wc := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let ξ₀ := fun z (η : 𝕋) => G (r z • (η : 𝔽)) + z • n
    let a' := f (Fin.last 6)
    let w₀ := fun ξ => (⟪u ξ, a'⟫ : ℝ)
    let Dc := fun t (η : 𝕋) => (⟪conformalField u n (ξ₀ t η), a'⟫ : ℝ)
    let Gc := fun t (η : 𝕋) => gradNormSq (homExt (y t)) η
    let Hc := fun t (η : 𝕋) => gradNormSq (homExt w₀) (ξ₀ t η)
    let Mc := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - (∫ η : 𝕋, y t η ∂σ) ^ 2
    let Rc := fun z => ∫ η, Bc z * Dc z η ^ 2 + Ac z * Gc z η + selfWRSigma * Hc z η +
      selfWRPotential z * y z η ^ 2 ∂σ
    let Lc := fun z => selfWRForm z (∫ η, Dc z η ∂σ) (∫ η : 𝕋, y z η ∂σ)
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫
    let Y₁ := fun z => ∫ η : 𝕋, y z η ∂σ
    let C₁ := fun z => 54 * r z * (∫ η : 𝕋, θ η * (y z η - Y₁ z) ^ 2 ∂σ)
    let V₀ := fun i z => harmonicProj 5 i (fun η : 𝕋 => y z η)
    let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
    let Th := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Zh n n z, V₀ (n + 1) z⟫ +
      C ((n : ℝ) + 6) z * ⟪Zh n (n + 2) z, V₀ (n + 1) z⟫
    let c := fun z => 62.5 * (α * z - w z)
    let Hf := fun z => 2 * r z * ∑' i, Th i z
    let κ := 54 * ‖S₀‖
    let θ₀ := NormedSpace.normalize (harmonicProj 5 2 θ)
    let D₂ := fun z => 2 * r z * (κ * y₀ z * ⟪θ₀, V₀ 2 z⟫)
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
    let τ := fun ξ => (⟪u ξ, Lₛ (G j)⟫ : ℝ)
    let kf := fun ξ => 1 + 0.10 * Zf ξ ^ 2
    let u₁ := fun ξ => kf ξ • Lₛ ξ
    let dk := fun ξ => 6 - 2 * 0.10 + 24 * 0.10 * Zf ξ ^ 2
    let Wf := fun ξ => 6.25 * kf ξ * ⟪ξ, G j⟫ - ⟪ξ, G j⟫ *
      (3 * gradInner (homExt u) (homExt u₁) ξ - dk ξ * ⟪u ξ, Lₛ ξ⟫) -
        ⟪u ξ, conformalField u₁ (G j) ξ⟫
    let Rf := fun ξ => 2 * 0.10 * w₀ ξ ^ 2 * Wf ξ
    let Af := fun ξ => c (Zf ξ) * w₀ ξ * τ ξ + 2 * ⟪ξ, G j⟫ * w₀ ξ * d (Zf ξ)
    let ε := M₀ - (∑ i : Fin 6, d₀ i.castSucc) / 7
    let l₀ := firstHarmonicMass u * x (Fin.last 6)
    let B' := (0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857
    B' ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l₀ →
    (1.049 + 1.30 * l₀) * B' + 1.63 * l₀ + 0.269 * p ^ 2 < 1 →
    ‖S₀‖ ^ 2 = 6 / (7 * M₀ ^ 2) * ((∑ i : Fin 6, (d₀ i.castSucc - ρ₀) ^ 2) / 7) →
    p < 1 → 0 ≤ ε → ε < 0.01465 + 0.040 * x (Fin.last 6) →
    selfWSRetained u e f d₀ ≤
      selfWSMeanCost u e f d₀ + (∫ z, Rc z ∂ν) - (∫ z, Lc z ∂ν) - (∫ z, Wc z * Mc z ∂ν) +
        ((∫ z, C₁ z ∂ν) + ∫ z, D₂ z ∂ν) + (∫ z, Hf z ∂ν) +
        ((∫ z, Hj z ∂ν) - ∫ z, Sj z ∂ν) +
        (∫ ξ : 𝕊, Af ξ + Rf ξ ∂μ) + selfWSSphere u e f S A t δ := by
  intro δ M₀ ρ₀ S₀ p α n B₀ π₀ β Y m b v G ν r h K Λ w d j u₀ y y₀ g R L A t p₀ B C s₀ Bc
    Ac Wc ξ₀ a' w₀ Dc Gc Hc Mc Rc Lc θ Y₁ C₁ V₀ Zh Th c Hf κ θ₀ D₂ x₀ sr q₀ Pq₀ W₀ E₀ Mr L₀ dr
    Pr J₀ Qj Nj Wj Hj Sj Zf τ kf u₁ dk Wf Rf Af ε l₀ B' hB h₃ hr hp he hε
  let s := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
  let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
  let μy := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
  have hu' := hu.toIsSmoothLink
  have hδ : δ < 1 := (Real.sqrt_lt' (by norm_num)).mpr (hv'.trans (by norm_num))
  have h₇ : α ^ 2 ≤ 0.10 := by
    obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu'
    have hmass : firstHarmonicMass u ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun i _ => hNN i)
    have hpos : 0 < firstHarmonicMass u := (by norm_num : (0 : ℝ) < 0.938).trans hs
    have hℓ : 0 ≤ x (Fin.last 6) := nonneg_of_mul_nonneg_right
      ((sq_nonneg _).trans_eq (hd₀' (Fin.last 6))) hpos
    exact (hd₀' _).trans_le
      ((mul_le_mul_of_nonneg_right hmass hℓ).trans (by rw [one_mul]; exact hl.le))
  have hβ : B' ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 := by
    unfold α
    rw [hd₀']
    exact hB
  have hw' := self_aw_two_matched hu hF Lₛ hL hL' j hs ht ht' hd₀ hA hA' hX h₆ hl hd hv hv'
    hZ hz' hze hw hB hr hp he hε
  have hz := self_wz_total hu' hA hA' hS h₀ hM Lₛ hL' hL δ (Real.sqrt_nonneg _) hδ h₇ hp.le hβ
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have ho := self_ws_mean hu hF f hA hA' hd₀ hd₀' (lt_trans (by norm_num) hs) ht ht'
    (hZ.trans (by norm_num)) hd hz' hze hX h₆ hl.le hv hv' hw.le ‖S₀‖ p rfl hp₀ hp.le hr h₃
  have hvar := self_ws_variance hu' e f β Y α
  have hrot := self_ws_center α (self_ws_rotation hu' e f (β + 95 * μy)).2
  exact self_ws_collect hw' hz ho.2.2.2.2.2 hvar.1 hvar.2 (self_ws_remainder u e f Lₛ j)
    (self_ws_odd β μy g p (α ^ 2) δ s (∫ z, e₀ z ^ 2 ∂ν)) hrot

end HarmonicMap
