module

public import HarmonicMap.Defs.SelfWSPenalty
public import HarmonicMap.Defs.SelfFO

/-!
# Spherical terms of the strong comparison in latitude coordinates

III.3B.3, III.5B–D and III.6A–B of `main.tex`. Separate the low
charges, the angular series, the signed first mode and the remaining
scalar terms. All use the same singular frame.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The mean, linear, quadratic and cubic charges paid by (RE11). -/
noncomputable def selfHRCharges (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (a₀ g b δ : ℝ) : ℝ :=
  let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
  let a := e (Fin.last 6)
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let Z := fun t (w : 𝔽) => B (r t • w) + t • a
  let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
  let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
  let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
  let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
  let x := fun c i t l => harmonicProj 5 i (fun η : 𝕋 => F c t η l)
  let X := fun c i t l => harmonicProj 5 i (fun η : 𝕋 => D c t η l)
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let s := fun t : ℝ => 1 - t ^ 2
  let I := fun t => b * ((12 / s t - 1.52 - δ) * (∑ k, ‖x 1 2 t k‖ ^ 2) +
    (∑ k, ‖X 1 2 t k‖ ^ 2) / s t)
  let H₂ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
  let D₂ := fun t => WithLp.toLp 2 (fun i => (H₂ t i - H₂ (-t) i) / 2)
  let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
  let b₂ := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
  let g₂ := fun t => D₂ t - (21 / 4 * t * s t) • b₂
  let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
  let D₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
  let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
  let E₁ := fun t => (1 / 2 : ℝ) • (D₀ t + D₀ (-t))
  let M := fun t => ‖O t‖ ^ 2 / 6
  let R₁ := fun t => (‖E₁ t‖ ^ 2 / 6 + 5 * M t) / s t
  let M₃ := fun t => ∑ k, ‖x (-1) 3 t k‖ ^ 2
  let Y := fun t (k : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f k.castSucc⟫ : ℝ) ∂σ
  let W₀ := fun t => WithLp.toLp 2 (fun k => (Y t k - Y (-t) k) / 2)
  let M₂ := fun t => ∑ k, ‖x (-1) 2 t k‖ ^ 2
  let J₂ := fun t => ((∑ k, ‖X (-1) 2 t k‖ ^ 2) + (12 - 24 * s t) * M₂ t) / s t
  let o := fun j => WithLp.toLp 2 (fun k => selfZonalCoeff ν (fun t => W₀ t k) j)
  let F₀ := fun i => selfFOWeight (2 * i + 3) * ‖o (2 * i + 3)‖ ^ 2
  a₀ * (∫ t, ‖g₂ t‖ ^ 2 / s t ∂ν) +
    (g * ((∫ t, R₁ t ∂ν) - 5.12 * (∫ t, M t ∂ν)) + 8.88 * (a₀ - g) * (∫ t, M t ∂ν)) +
    (∫ t, I t ∂ν) +
    ((13.5 * g * (∫ t, M₂ t ∂ν) + 1.44 * g * (∫ t, J₂ t ∂ν)) + a₀ * (∑' i, F₀ i)) +
    36 * a₀ * (∫ t, M₃ t ∂ν)

/-- The spherical density above angular degree three, at one latitude parity. -/
noncomputable def selfHRDensity (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (c : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
  let a := e (Fin.last 6)
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let Z := fun t (w : 𝔽) => B (r t • w) + t • a
  let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
  let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
  let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
  let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
  let x := fun i t l => harmonicProj 5 i (fun η : 𝕋 => F t η l)
  let X := fun i t l => harmonicProj 5 i (fun η : 𝕋 => D t η l)
  ((∑ k, ‖X (j + 4) t k‖ ^ 2) +
    sphericalEigenvalue 5 (j + 4) * (∑ k, ‖x (j + 4) t k‖ ^ 2)) / (1 - t ^ 2)

/-- The diagonal cubic source in (RE12). -/
noncomputable def selfHRSource (x : Fin 7 → ℝ) (s : ℝ) (i : Fin 6) : ℝ :=
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  let a := fun i : Fin 6 => Real.sqrt (x i.castSucc)
  let c := Real.sqrt (16 * s / 6237)
  let k := (99 : ℝ) / 128
  let S := ∑ i, a i
  let t := ∑ i, a i * δ i
  let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - t)
  let d := 15.36 - 12.9 * v
  let Di := fun i => d + 38 / 13 * δ i - 3.44 * δ i ^ 2
  2 * c * (k * Di i * a i - b i)

/-- Signed first-mode cost through the two-mode reduction preceding (FL3). -/
noncomputable def selfHRFirst (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α x : Fin 7 → ℝ) : ℝ :=
  let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
  let a := e (Fin.last 6)
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let Z := fun t (w : 𝔽) => B (r t • w) + t • a
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
  let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
  let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 *
    ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
  let M := 75 * Real.pi / 256
  let D := Matrix.diagonal (fun i : Fin 6 => Real.sqrt 6 / (7 * M) * α i.castSucc)
  let W := fun z => A z - D
  let C := fun (Y : ℝ → 𝕄) (h : ℝ → ℝ) => Matrix.of (fun i j => ∫ z, h z * Y z i j ∂ν)
  let d₁ := Real.sqrt (6 / 7)
  let d₃ := Real.sqrt (32 / 2079)
  let d₅ := Real.sqrt (32 / 2079 * (216 / 5577))
  let e₃ := fun z => r z * (z ^ 2 - 1 / 9) / d₃
  let e₅ := fun z => r z * (z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143) / d₅
  let k := (99 : ℝ) / 128
  let c := Real.sqrt (16 * firstHarmonicMass u / 6237)
  let L := Matrix.diagonal (fun i : Fin 6 => c * k * Real.sqrt (x i.castSucc))
  let ψ₁ := M / d₁
  let ψ₅ := 9 * M / (11440 * d₅)
  let W₃ := C W e₃
  let W₅ := C W e₅ + ψ₅ • D
  let N := (∫ t, ‖A t‖ ^ 2 ∂ν) - ‖ψ₁ • D‖ ^ 2 - ‖W₃ + L‖ ^ 2 - ‖W₅‖ ^ 2
  let d := selfHRSource x (firstHarmonicMass u)
  (11.68 * ‖W₃‖ ^ 2 + (∑ i, d i * W₃ i i)) + (18.8 * ‖W₅‖ ^ 2 + 50.4 * N)

/-- The scalar correction K including the completion of the angular cubic. -/
noncomputable def selfHRK (x : Fin 7 → ℝ) (s : ℝ) : ℝ :=
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  let l := s * ℓ
  let m := Real.sqrt v
  let a := fun i : Fin 6 => Real.sqrt (x i.castSucc)
  let c := Real.sqrt (16 * s / 6237)
  let k := (99 : ℝ) / 128
  let S := ∑ i, a i
  let t := ∑ i, a i * δ i
  let η := (∑ i, δ i ^ 3) / (7 * v)
  let d := 15.36 - 12.9 * v
  let Dₛ := 16.70 - 20.1 * m - 37.7 * v
  let Rₛ := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
  let ρ := Rₛ / (42 * v)
  let ε := (7 - ℓ) / 6 + η / 2 - ρ
  let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * t ^ 2 / (7 * v)
  let Cₛ := (2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ)) / Dₛ +
    c ^ 2 * (2 * k * (11.5 * (7 - ℓ) + 31.5 * v) -
      k ^ 2 * (d * (7 - ℓ) + 7 * (38 / 13) * v - 3.44 * (7 * v) * ((7 - ℓ) / 6 + η)))
  Cₛ - 0.02577 * s - 3.112 * s * v + (0.0606 + 1.034 * v) * l

/-- The two mean penalties and the scalar correction, before multiplication by t. -/
noncomputable def selfHRCorrection (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (γ : ℝ) : ℝ :=
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let m := Real.sqrt v
  let M := fun r => ⟪sphereAverage u, f r⟫
  let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let b₂ := fun r => ⟪B, f r⟫
  let Ps := selfREPenalty ℓ v (γ * (1 - m)) 13.25 (selfStrongMoment M) (selfStrongMoment b₂)
  let Py := selfREPenalty ℓ v 1.644 8.5 (selfWeakMoment M) (selfWeakMoment b₂)
  (-selfHRK x (firstHarmonicMass u)) + Ps + Py

/-- The strong comparison after the allocation of all spherical terms. -/
def selfHRBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α x : Fin 7 → ℝ) : Prop :=
  let M₀ := 75 * Real.pi / 256
  let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
  let p := 52 * ‖S₀‖ / 6.85
  let n := e (Fin.last 6)
  let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let m := π₀ (sphereAverage u)
  let b := π₀ B₀
  let v := m + (0.2 : ℝ) • b
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let σ₀ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
  let a₀ := selfWSScale u e f α
  let b₀ := g + (0.05 + 0.19 * p ^ 2)
  let ℓ := x (Fin.last 6)
  let l := firstHarmonicMass u * ℓ
  let w := Real.sqrt (spread x - (1 - ℓ) ^ 2 / 6)
  let δ := max (40 * w - 6.72) 0
  let t := a₀ / (1 - w)
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
  let D := selfHRDensity u e f
  let H := fun c z => ∑' i, D c i z
  g < 5 / 3 ∧ σ₀ ≤ 1 ∧
    (∀ c, c = 1 ∨ c = -1 →
      (∀ᵐ z ∂ν, Summable (fun i => D c i z)) ∧ Integrable (H c) ν) ∧
    selfWSBase u e f α +
      (selfHRCharges u e f a₀ g b₀ δ + t * selfHRFirst u e f α x +
        σ₀ * ((∫ z, H 1 z ∂ν) + ∫ z, H (-1) z ∂ν) +
        t * selfHRCorrection u e f x (12.48 - δ) - 0.0165 * t * l) ≤ 0

end HarmonicMap
