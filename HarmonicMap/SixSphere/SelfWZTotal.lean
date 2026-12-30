module

public import HarmonicMap.Defs.SelfWS
public import HarmonicMap.SixSphere.SelfWZJoint
public import HarmonicMap.SixSphere.SelfWZRestoreSum
public import HarmonicMap.SixSphere.SelfWZSigned
public import HarmonicMap.SixSphere.SelfWZFour
public import HarmonicMap.SixSphere.SelfWZTwoStrong

/-!
# The positive weak angular degrees

III.4G.4 of `main.tex`. Return the weak comparison to the original
products in (4C.2)–(4C.5). The scalar and mean terms are kept separate
for the comparison in (XY3a) and (XO).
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

/-- (4C.2)–(4C.5) together with the weak spherical cost and the terms of (AW2). -/
theorem self_wz_total {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {d₀ : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = d₀ i • e i)
    {S : 𝓛 →ₗᵢ[ℝ] 𝓛} (hS : Function.Involutive S)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, S φ = φ)
    (hM : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ))
    (Tₛ : 𝔼 →L[ℝ] 𝔼) (ht : ∀ i : Fin 6, Tₛ (e i.castSucc) = f i.castSucc)
    (hT : Tₛ (e (Fin.last 6)) = 0)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hl : d₀ (Fin.last 6) ^ 2 ≤ 0.10) :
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
    let s := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let L := 10 * α ^ 2
    let W := 15.375 - 10 / (1 + 5.5 * P)
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let t := A / (1 - δ)
    let hB := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt (α ^ 2) + 0.369 * Real.sqrt R) ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * L)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let C := fun i (z : ℝ) => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
    let s₀ := fun z : ℝ => 1 - z ^ 2
    let Bc := fun z => selfWRBc + 1.14 * s₀ z
    let Ac := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let Wc := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let Cc := fun z : ℝ => selfWRFourC β Y (z ^ 2)
    let k := fun z => 2 * α * z * Cc z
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
    let Pc := fun z => (Wc z + 2.625 + 2.15) * Mc z
    let Jc := fun z => k z * ((Mc z - Mc (-z)) / 4)
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫
    let Y₁ := fun z => ∫ η : 𝕋, y z η ∂σ
    let C₁ := fun z => 54 * r z * (∫ η : 𝕋, θ η * (y z η - Y₁ z) ^ 2 ∂σ)
    let V₀ := fun i z => harmonicProj 5 i (fun η : 𝕋 => y z η)
    let x := fun z : ℝ => z ^ 2
    let l := α ^ 2
    let qE := fun z => (31 - 20 * x z + 18 * x z ^ 2 - 6.5 * x z ^ 3) * R +
      (395 - 76.5 * x z) * l * x z
    let qO := fun z => (70 - 47 * x z + 29 * x z ^ 2 - 6 * x z ^ 3) * R +
      (417 - 134.5 * x z) * l * x z
    let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
    let Th := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Zh n n z, V₀ (n + 1) z⟫ +
      C ((n : ℝ) + 6) z * ⟪Zh n (n + 2) z, V₀ (n + 1) z⟫
    let c := fun z => 62.5 * (α * z - w z)
    let Hf := fun z => 2 * r z * ∑' i, Th i z
    let κ := 54 * ‖S₀‖
    let θ₀ := NormedSpace.normalize (harmonicProj 5 2 θ)
    let L₂ := fun z => (2 : ℝ) • Zh 1 1 z
    let L₃ := fun z => (Real.sqrt 3 / 2)⁻¹ • Zh 1 3 z
    let P₂ := fun z => 2 * r z * (C (-1) z * ⟪(1 / 2 : ℝ) • L₂ z, V₀ 2 z⟫ +
      C 7 z * ⟪(Real.sqrt 3 / 2) • L₃ z, V₀ 2 z⟫ + κ * y₀ z * ⟪θ₀, V₀ 2 z⟫)
    let D₂ := fun z => 2 * r z * (κ * y₀ z * ⟪θ₀, V₀ 2 z⟫)
    let S₂ := fun z : ℝ =>
      let Sv := (1 / 2 : ℝ) • (L₂ z - L₂ (-z))
      let R₁ := (1 / 2 : ℝ) • (L₂ z + L₂ (-z)) - (κ / 54) • θ₀
      let Qv := (1 / 2 : ℝ) • (L₃ z + L₃ (-z))
      let Tv := (1 / 2 : ℝ) • (L₃ z - L₃ (-z))
      1.30 * r z * ‖Sv‖ ^ 2 + 5 * ‖R₁‖ ^ 2 + 11 * (‖Qv‖ ^ 2 + ‖Tv‖ ^ 2)
    let H₂ := fun z : ℝ =>
      let Uv := (1 / 2 : ℝ) • (V₀ 2 z + V₀ 2 (-z))
      let Wv := (1 / 2 : ℝ) • (V₀ 2 z - V₀ 2 (-z))
      S₂ z + r z * ((qE z + 37 * p ^ 2) * ‖Uv‖ ^ 2 + (qO z + 52 * p ^ 2) * ‖Wv‖ ^ 2)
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
    p ≤ 1 →
    (0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 →
    6 * (t - s) * (∫ z, e₀ z ^ 2 ∂ν) + (∫ z, H₂ z ∂ν) + (∫ z, P₂ z ∂ν) ≤
    (∫ z, Rc z ∂ν) - (∫ z, Lc z ∂ν) - (∫ z, Pc z ∂ν) + (∫ z, Jc z ∂ν) +
      ((∫ z, C₁ z ∂ν) + ∫ z, D₂ z ∂ν) + (∫ z, Hf z ∂ν) +
      ((∫ z, Hj z ∂ν) - ∫ z, Sj z ∂ν) +
      ((∫ ξ : 𝕊, Af ξ + Rf ξ ∂μ) - (∫ z, Jf z ∂ν) - ∫ ξ : 𝕊, Rf ξ ∂μ) +
      selfWSHigh u e f + selfWSTwo u e f d₀ + selfWSOne u e f + hB * selfWSOneMass u e f +
      (α ^ 2 * (1.7 * ‖b‖ + 56.5 * ‖v‖) ^ 2 / 24 + 0.20 * α ^ 2) +
      s / (1 + 0.53 * s) * (Real.sqrt 0.8 * |β| + Real.sqrt 0.83 * |Y / 10|) ^ 2 +
      selfWSSphere u e f S A t δ + W * (∫ z, e₀ z ^ 2 ∂ν) := fun hp hb =>
  have ha := self_wz_joint hu hA hA' hS h₀ hM δ hδ hδ' hl hp hb
  have hs := self_wz_two_strong hu hA
  have h₁ := self_wz_four hu hA ha.2.2.2.1 ha.1
  have h₂ := self_wz_signed hu e f (d₀ (Fin.last 6)) Tₛ ht hT ha.2.1 ha.2.2.1 ha.2.2.2.2.1
  have hj := ha.2.2.2.2.2
  self_wz_restore_sum hj.2.2.2 h₁ h₂ hs.2

end HarmonicMap
