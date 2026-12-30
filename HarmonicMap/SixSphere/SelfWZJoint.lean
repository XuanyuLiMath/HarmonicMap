module

public import HarmonicMap.SixSphere.SelfWZHigher
public import HarmonicMap.SixSphere.SelfWZMatched
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The joint angular comparison

III.4G.4 of `main.tex`. Combine the first and higher modes before
restoring the original signed interactions.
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

/-- All positive angular degrees in the weak part of the comparison. -/
theorem self_wz_joint {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {d₀ : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = d₀ i • e i)
    {S : 𝓛 →ₗᵢ[ℝ] 𝓛} (hS : Function.Involutive S)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, S φ = φ)
    (hM : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ))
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
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => y z η)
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
    let Z := fun i z => ∑ k : Fin 6, degreeStep 5 1 k (B i k z)
    let C := fun i (z : ℝ) => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let Q := fun z : ℝ => X v + (2.625 * z ^ 2 - 0.575) • X b
    let f₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 z + Z 0 (-z)) - Q z)
    let g₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 z - Z 0 (-z)))
    let U₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 2 z + Z 2 (-z)) + Q z)
    let T₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 2 z - Z 2 (-z)))
    let H := fun z => (10 * (1 - z ^ 2) + 2) * ‖f₀ z‖ ^ 2 + (6 * (1 - z ^ 2) + 1) * ‖g₀ z‖ ^ 2 +
      12 * ‖U₀ z‖ ^ 2 + 15 * ‖T₀ z‖ ^ 2
    let M := fun z => 2 * r z * (C 0 z * ⟪Z 0 z, V z⟫ + C 6 z * ⟪Z 2 z, V z⟫)
    let T := fun z => y₀ z * ⟪V z, X (J z)⟫ +
      (62.5 * (α * z - w z) * ⟪V z, X j⟫ + 2 * r z * d z * ⟪X j, V z⟫)
    let U := fun z => 62.5 * (α * z - w z) * ⟪V z, ∑ i, (j i : ℝ) • B 1 i z⟫
    let D := fun z => ∑ i : Fin 6, ‖B 1 i z‖ ^ 2
    let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
    let s₀ := fun z : ℝ => 1 - z ^ 2
    let Bc := fun z => selfWRBc + 1.14 * s₀ z
    let Ac := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let Wc := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let Cc := fun z : ℝ => selfWRFourC β Y (z ^ 2)
    let k := fun z => 2 * α * z * Cc z
    let E₂ := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O₂ := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let P₀ := fun i => harmonicProj 6 i (fun ξ : 𝕊 => ⟪u ξ, f (Fin.last 6)⟫)
    let J₂ := fun r => harmonicProj 6 2 (fun ξ => ⟪u ξ, f r⟫)
    let Q₀ := selfEvenAngularMass e (selfWeakTarget (selfRadialEven S J₂))
    let U₂ := ‖selfRadialOdd S J₂ (Fin.last 6)‖ ^ 2
    let W₃ := fun i => selfWeakTarget (fun r => harmonicProj 6 (2 * i + 3) (fun ξ => ⟪u ξ, f r⟫))
    let N₃ := fun i => selfOddMass (W₃ i)
    let d₃ := fun i : ℕ => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let K₃ := 34 * N₃ 1 + ∑' i, d₃ i * N₃ (i + 2)
    let φ := harmonicProj 6 3 (fun ξ => ⟪u ξ, f (Fin.last 6)⟫)
    let p₃ := (2 : ℝ)⁻¹ • (φ + S φ)
    let q := (2 : ℝ)⁻¹ • (φ - S φ)
    let Z₀ := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), n⟫ * φ ξ ∂μ) ^ 2
    let Rw := 12 * ‖p₃‖ ^ 2 + 6 * (1 - δ) * ‖q‖ ^ 2 + 6 * δ * Z₀
    let R₀ := A * (∑' i, sphericalEigenvalue 6 (2 * i + 4) * ‖P₀ (2 * i + 4)‖ ^ 2) +
      8.88 * A * U₂ + 1.644 * t * Q₀ + t * (Rw + 0.671 * K₃)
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
    let J₁ := fun z => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J z⟫ * y z η ^ 2 ∂σ) -
      ⟪sphereMul 5 (J z) (V₀ 0 z), V z⟫
    let x := fun z : ℝ => z ^ 2
    let l := α ^ 2
    let qE := fun z => (31 - 20 * x z + 18 * x z ^ 2 - 6.5 * x z ^ 3) * R +
      (395 - 76.5 * x z) * l * x z
    let qO := fun z => (70 - 47 * x z + 29 * x z ^ 2 - 6 * x z ^ 3) * R +
      (417 - 134.5 * x z) * l * x z
    let A₂ := fun z => r z * ((qE z + 37 * p ^ 2) * ‖E₂ z‖ ^ 2 +
      (qO z + 52 * p ^ 2) * ‖O₂ z‖ ^ 2)
    let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
    let Ah := fun n z => (selfModeU n)⁻¹ • Zh n n z
    let Th := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Zh n n z, V₀ (n + 1) z⟫ +
      C ((n : ℝ) + 6) z * ⟪Zh n (n + 2) z, V₀ (n + 1) z⟫
    let Mh := fun n z => ∑ i : Fin 6, ‖B n i z‖ ^ 2
    let Sh := fun z => 4.42 * r z * ‖Ah 2 z‖ ^ 2 + 5.6 * ‖Ah 3 z‖ ^ 2 +
      2 * Mh 2 z + 2 * Mh 3 z + 15.3 * (∑' i, Mh (i + 4) z)
    let c := fun z => 62.5 * (α * z - w z)
    let Jh := fun z => ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η : 𝕋 => p₀ z η i)
    let Kh := fun z => c z * (∫ η : 𝕋, (y z η - y₀ z) * ⟪p₀ z η, j⟫ ∂σ)
    let Th₀ := fun z => 2 * r z * (∑' n, Th n z) - 2 * r z * Th 0 z - 2 * r z * Th 1 z
    let Kh₀ := fun z => Kh z - c z * ⟪V₀ 1 z, Jh z⟫
    p ≤ 1 →
    (0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 →
    Integrable M ν ∧ Integrable T ν ∧ Integrable U ν ∧ Integrable Th₀ ν ∧ Integrable Kh₀ ν ∧
    Integrable Sh ν ∧ Integrable H ν ∧ Integrable D ν ∧
    6 * (t - s) * (∫ z, e₀ z ^ 2 ∂ν) + (∫ z, A₂ z ∂ν) ≤
    (∫ z, Rc z ∂ν) - (∫ z, Lc z ∂ν) - (∫ z, Pc z ∂ν) + (∫ z, Jc z ∂ν) +
      (∫ z, C₁ z ∂ν) + (∫ z, Sh z ∂ν) + ((∫ z, M z ∂ν) + ∫ z, Th₀ z ∂ν) +
      ((∫ z, T z ∂ν) + (∫ z, U z ∂ν) + ∫ z, Kh₀ z ∂ν) + (∫ z, J₁ z ∂ν) +
      (∫ z, H z ∂ν) + hB * (∫ z, D z ∂ν) +
      (α ^ 2 * (1.7 * ‖b‖ + 56.5 * ‖v‖) ^ 2 / 24 + 0.20 * α ^ 2) +
      s / (1 + 0.53 * s) * (Real.sqrt 0.8 * |β| + Real.sqrt 0.83 * |Y / 10|) ^ 2 +
      R₀ + W * (∫ z, e₀ z ^ 2 ∂ν) := by
  intro M₀ ρ₀ S₀ p α n B₀ π₀ β Y m b v G ν r h K Λ w d j J X u₀ y V y₀ g s P R L W A t hB p₀ B
    Z C Q f₀ g₀ U₀ T₀ H M T U D e₀ s₀ Bc Ac Wc Cc k E₂ O₂ P₀ J₂ Q₀ U₂ W₃ N₃ d₃ K₃ φ p₃ q Z₀ Rw
    R₀ ξ₀ a' w₀ Dc Gc Hc Mc Rc Lc Pc Jc θ Y₁ C₁ V₀ J₁ x l qE qO A₂ Zh Ah Th Mh Sh c Jh Kh Th₀
    Kh₀ hp hb
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hp' : p ^ 2 ≤ 1 := by nlinarith only [hp, hp₀]
  have hl' : d₀ (Fin.last 6) ^ 2 ≤ 0.1 := by linarith only [hl]
  obtain ⟨-, i₂, i₃, iM, iT, iU, iH, iD, h₁⟩ :=
    self_wz_matched hu hA hA' hS h₀ hM p δ hδ hδ' hl' hp' hb
  obtain ⟨it, ik, is, h₂⟩ := self_wz_higher hu hA hl hp hb i₂ i₃
  exact ⟨iM, iT, iU, it, ik, is, iH, iD, self_wz_merge h₂ h₁⟩

end HarmonicMap
