module

public import HarmonicMap.SixSphere.SelfOSComplete
public import HarmonicMap.SixSphere.SelfHBOddTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The odd comparison through degree three

III.5D–5F of `main.tex`. Charge the odd mean and the quadratic
on the same link as the first harmonic. Keep the shifted cubic
square and the zonal cubic mass.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hb_complete_sum {A B W F J S Y N C X D U V R : ℝ}
    (he : A ≤ B + W + F + J + S + Y + N)
    (ht : C + F + X + W + |D| + 10.81 * U + 15 * V ≤ R) :
    A + C + X + |D| + 10.81 * U + 15 * V ≤ B + J + S + Y + N + R := by
  linarith only [he, ht]

/-- The odd comparison with all three adjacent pairings and the signed mean interaction. -/
theorem self_hb_odd_complete {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) {s₀ w ℓ : ℝ}
    (hs : 0 ≤ s₀) (hs' : s₀ ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 0.059) (hl : 0 ≤ ℓ)
    (hα : α (Fin.last 6) ^ 2 ≤ 0.10) :
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * (75 * Real.pi / 256))) •
      diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let B' := 4.52 - 2.23 * p ^ 2
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := π₀ b₀
    let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
    let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
    let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
    let R' := selfWRSixR β (10 * (y₀ + 0.2 * β))
    let L := 10 * α (Fin.last 6) ^ 2
    let δ := α (Fin.last 6) * (β + 95 * y₀)
    let q₀ := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d₀ := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q₀ t w + (-1 : ℝ) • q₀ (-t) w)
    let G := fun t w => (1 / 2 : ℝ) • (d₀ t w - (-1 : ℝ) • d₀ (-t) w)
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E := fun t => (1 / 2 : ℝ) • (D t + D (-t))
    let H₀ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun i => (H₀ t i - H₀ (-t) i) / 2)
    let x := fun t k => harmonicProj 5 0 (fun η : 𝕋 => F t η k)
    let y := fun t k => harmonicProj 5 1 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 0 (fun η : 𝕋 => G t η k)
    let Y := fun t k => harmonicProj 5 1 (fun η : 𝕋 => G t η k)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let I := fun t => selfPairRaw 0 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t) (Y t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let H := fun t => selfAKTrace (O t)
    let c := 7 * (∫ t, t * H t ∂ν)
    let R₀ := fun t => H t - c * t
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let J₂ := fun t => 2 * δ * t * ((S t * (selfAKSym (A t))ᵀ).trace +
      (N t * (selfAKSkew (A t))ᵀ).trace)
    let Y₁ := fun t => ‖selfAKSym (A t) - S₀‖ ^ 2
    let Z₁ := fun t => t ^ 2 * ‖selfAKSkew (A t)‖ ^ 2
    let M₁ := fun t => ‖O t‖ ^ 2 / 6
    let T₁ := fun t => (‖E t‖ ^ 2 / 6 + 5 * M₁ t) / s t
    let D₂ := fun z k => harmonicProj 5 2 (fun η : 𝕋 => F z η k)
    let T₂ := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let I₂ := fun t => selfPairRaw 1 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (y t) (D₂ t) (Y t) (T₂ t)
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D₂ t k))
    let l := α (Fin.last 6) ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let hB := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R') ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
    let d := 0.05 + 0.19 * p ^ 2
    let W₀ := fun t => (7.90 * p ^ 2 - 1.6 * t ^ 2) * H t ^ 2 - 24.5 * R₀ t ^ 2
    let U₀ := fun t => 1.30 * r t * ‖S t‖ ^ 2
    let T := (54 : ℝ) • S₀
    let K := fun z : ℝ => selfWRBc + 1.14 * (1 - z ^ 2)
    let U := fun z => K z * (‖E z‖ ^ 2 / 6)
    let D₁ := fun z => selfAKDiagonal (S z) (N z) (H z) z
    let t := selfAKRatio
    let P := fun z => S z + N z - (H z / Real.sqrt 6) • (1 : 𝕄)
    let J₃ := fun z => ∫ η : 𝕋, selfAKTheta T η *
      ⟪selfAKLinear (P z) η, selfAKLinear (P z) η⟫ ∂σ
    let B₃ := fun z => degreePart 5 3 (F z)
    let C := fun z => selfAKCubic T (P z) (S z) (-t z / 4)
    let E₃ := fun z => ∫ η : 𝕋, 155 * ‖B₃ z η‖ ^ 2 + 2 * ⟪C z η, B₃ z η⟫ ∂σ
    let Q := fun z => ∫ η : 𝕋, 155 * ‖B₃ z η + (155 : ℝ)⁻¹ • C z η‖ ^ 2 ∂σ
    let V := fun z => U z + D₁ z + r z * (J₃ z + E₃ z)
    let n₀ := 3 / 16 * ‖b₀‖ ^ 2
    let n₁ := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) •
      u ξ ∂μ‖ ^ 2
    let n₂ := degreeMass u 2 - n₀ - n₁
    let W₄ := ∑' i : ℕ, degreeMass u (2 * i + 4)
    let J₀ := 0.507 * s₀ * w + 0.0315 * (s₀ * ℓ) + 3.2 * ‖sphereAverage u‖ ^ 2
    let L₀ := (4.41 - 2.19 * Real.sqrt (w / 0.059) + 2.84 * ℓ) * n₁ +
      (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W₄
    let G₅ := fun t => degreePart 5 2 (F t)
    let V₅ := fun t => 30.15375 * s t - 3.2385 * s t ^ 2 - 0.14025 * s t ^ 3
    let A₅ := fun t => ∫ η : 𝕋, selfAKTheta T η * ⟪W t, G₅ t η⟫ ∂σ
    let U₅ := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) •
      (∫ η : 𝕋, ⟪(η : 𝔽), F t η⟫ • (η : 𝔽) ∂σ) - ∫ η : 𝕋, F t η ∂σ)
    let I₅ := fun t => 2 * r t * A₅ t - Real.sqrt 5 / 3 * V₅ t * ⟪W t, U₅ t⟫
    let M₅ := fun t => ∑ k, ‖D₂ t k‖ ^ 2
    let x₃ := fun t k => harmonicProj 5 3 (fun η : 𝕋 => F t η k)
    let X₃ := fun t k => harmonicProj 5 3 (fun η : 𝕋 => G t η k)
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let I₃ := fun t => selfPairRaw 2 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (D₂ t) (x₃ t) (T₂ t) (X₃ t)
    let M₃ := fun t => ∑ k, ‖x₃ t k‖ ^ 2
    let E₅ := fun t => ((∑ k, ‖T₂ t k‖ ^ 2) + (12 - 24 * s t) * M₅ t) / s t
    let B₄ := fun t k => harmonicProj 5 4 (fun η : 𝕋 => F t η k)
    let j₄ := fun t k => harmonicProj 5 2 (fun η : 𝕋 => currentOperator (F t) η k)
    let C₂ := fun t => ∑ k, ⟪j₄ t k, D₂ t k⟫
    let L₄ := fun t => (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (B₄ t k)
    let V₂ := fun t => selfHBAngular p (r t) (C₂ t) (D₂ t) (L₄ t)
    let Q₂ := fun t => (selfWRBc + 1.14 * s t) * (∑ k, ‖T₂ t k‖ ^ 2)
    let N₂ := fun t => t ^ 2 * M₅ t
    let Y₂ := fun t => ‖U₂ t‖ ^ 2
    let H₅ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let D₀ := fun t => WithLp.toLp 2 (fun i => (H₅ t i + H₅ (-t) i) / 2)
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R'))
    let a₀ := selfWSScale u e f α
    let o := fun j => WithLp.toLp 2 (fun i : Fin 6 => selfZonalCoeff ν (fun t => W t i) j)
    let W₅ := fun k => selfFOWeight (2 * k + 3) * ‖o (2 * k + 3)‖ ^ 2
    let V₀ := fun t => (6.3536 + 1.14 * s t) * ‖D₀ t‖ ^ 2 + selfFEPotential t * ‖W t‖ ^ 2
    let C₅ := fun t => (1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ) * ‖W t‖ ^ 2
    p < 1 → p ^ 2 ≤ 17 * s₀ * w → 0 ≤ n₂ → J₀ + (0.55 + 2.41 * ℓ) * n₀ + L₀ < 0.03460 * s₀ →
    (0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α (Fin.last 6) ^ 2 →
    (1.049 + 1.30 * l) * ((0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1 →
      |∫ z, I z ∂ν| + |∫ z, I₂ z ∂ν| + (∫ z, U₀ z ∂ν) + 5 * (∫ z, Y₁ z ∂ν) +
        (∫ z, r z * Q z ∂ν) + (∫ t, C₅ t ∂ν) + (0.84 + 0.38 * τ) * ‖o 3‖ ^ 2 +
        |∫ t, I₃ t ∂ν| + 10.81 * (∫ t, N₂ t ∂ν) + 15 * (∫ t, Y₂ t ∂ν) ≤
          (∫ z, V z ∂ν) + ((∫ z, W₀ z ∂ν) - (0.32 + 0.65 * l) * c ^ 2) +
          g * ((∫ z, T₁ z ∂ν) - 5.12 * (∫ z, M₁ z ∂ν)) +
          (8.88 * (d + 0.08 * (R' + L)) - hB) * (∫ z, M₁ z ∂ν) +
          (∫ z, J₂ z ∂ν) +
          (0.34 + 0.544 * Real.sqrt (R' * L)) * ‖S₀‖ ^ 2 +
          (5 + 4 * δ ^ 2 / B') * (∫ z, Y₁ z ∂ν) + 2.92 * (∫ z, Z₁ z ∂ν) +
          ((∫ t, V₂ t ∂ν) + (∫ t, Q₂ t ∂ν) + (∫ t, I₅ t ∂ν) +
            (13.5 * g * (∫ t, M₅ t ∂ν) + 1.44 * g * (∫ t, E₅ t ∂ν)) +
            (19 + 41 * τ) * (∫ t, M₃ t ∂ν) + ((∫ t, V₀ t ∂ν) + a₀ * ∑' k, W₅ k)) := by
  intro m S₀ p B' ι a r Z b₀ π₀ b v β y₀ R' L δ q₀ d₀ F G A₀ D O E H₀ W x y X Y ν s J M I g H c
    R₀ S N A J₂ Y₁ Z₁ M₁ T₁ D₂ T₂ I₂ U₂ l j hB d W₀ U₀ T K U D₁ t P J₃ B₃ C E₃ Q V n₀ n₁ n₂
    W₄ J₀ L₀ G₅ V₅ A₅ U₅ I₅ M₅ x₃ X₃ τ I₃ M₃ E₅ B₄ j₄ C₂ L₄ V₂ Q₂ N₂ Y₂ H₅ D₀ χ a₀ o W₅ V₀ C₅
    hp hpw h₂ hj h₄ h₃
  have he := self_os_complete hu hA hs hs' hw hw' hl hα hp hpw h₂ hj h₄
  have ht := self_hb_odd_total hu hA hp hα h₃
  exact hb_complete_sum he.2.2.2.2.2.2.2.2.2.2.2.2 ht.2.2.2.2.2.2.2.2.2.2.2.2.2

end HarmonicMap
