module

public import HarmonicMap.SixSphere.SelfOSMatched
public import HarmonicMap.SixSphere.SelfOSRecover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The odd first harmonic with its cubic square

III.5E–5F of `main.tex`. Combine the two odd interactions
with the unshifted energy of (AK1). Keep the full
positive cubic square, the two strong terms of (AW2)
and the signed first harmonic of (4G.1).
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

private theorem os_complete_sum {I I₂ J P g T M W d F Z R L X b v B Y N A C H G h δ Q V : ℝ}
    (hi : |I| + |I₂| + 5 * Y ≤ J + P + g * (T - 5.72 * M) + W + d * F + Z +
      0.7104 * (R + L) * X + (0.34 + 0.544 * Real.sqrt (R * L)) * b ^ 2 +
      (5 + 4 * v ^ 2 / B) * Y + 2.92 * N)
    (hc : J + P + g * (T - 5.72 * M) + 0.7104 * (R + L) * X + A ≤
      G + (C - H) + g * (T - 5.12 * M) + (8.88 * (δ + 0.08 * (R + L)) - h) * M)
    (hq : G + Q ≤ V) :
    |I| + |I₂| + A + 5 * Y + Q ≤ V + (C - H) + g * (T - 5.12 * M) +
      (8.88 * (δ + 0.08 * (R + L)) - h) * M + W + d * F + Z +
      (0.34 + 0.544 * Real.sqrt (R * L)) * b ^ 2 + (5 + 4 * v ^ 2 / B) * Y + 2.92 * N := by
  linarith only [hi, hc, hq]

/-- (FI25) and the odd comparison on the original smooth link, retaining the cubic square. -/
theorem self_os_complete {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let A₂ := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (D₂ t k))
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D₂ t k))
    let W₂ := fun t => selfOCZ (r t) * ‖A₂ t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        ((∑ k, ‖D₂ t k‖ ^ 2) - ‖A₂ t‖ ^ 2 - ‖U₂ t‖ ^ 2) + selfOCY (r t) * ‖U₂ t‖ ^ 2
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
    p < 1 → p ^ 2 ≤ 17 * s₀ * w → 0 ≤ n₂ → J₀ + (0.55 + 2.41 * ℓ) * n₀ + L₀ < 0.03460 * s₀ →
    (0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α (Fin.last 6) ^ 2 →
      Integrable I ν ∧ Integrable I₂ ν ∧ Integrable U₀ ν ∧ Integrable Y₁ ν ∧
      Integrable (fun z => r z * Q z) ν ∧ Integrable V ν ∧ Integrable W₀ ν ∧
      Integrable T₁ ν ∧ Integrable M₁ ν ∧ Integrable W₂ ν ∧ Integrable J₂ ν ∧ Integrable Z₁ ν ∧
      |∫ z, I z ∂ν| + |∫ z, I₂ z ∂ν| + (∫ z, U₀ z ∂ν) + 5 * (∫ z, Y₁ z ∂ν) +
        (∫ z, r z * Q z ∂ν) ≤ (∫ z, V z ∂ν) + ((∫ z, W₀ z ∂ν) - (0.32 + 0.65 * l) * c ^ 2) +
          g * ((∫ z, T₁ z ∂ν) - 5.12 * (∫ z, M₁ z ∂ν)) +
          (8.88 * (d + 0.08 * (R' + L)) - hB) * (∫ z, M₁ z ∂ν) +
          (∫ z, W₂ z ∂ν) + selfFOH g * (∫ z, ‖W z‖ ^ 2 ∂ν) + (∫ z, J₂ z ∂ν) +
          (0.34 + 0.544 * Real.sqrt (R' * L)) * ‖S₀‖ ^ 2 +
          (5 + 4 * δ ^ 2 / B') * (∫ z, Y₁ z ∂ν) + 2.92 * (∫ z, Z₁ z ∂ν) := by
  intro m S₀ p B' ι a r Z b₀ π₀ b v β y₀ R' L δ q₀ d₀ F G A₀ D O E H₀ W x y X Y ν s J M I g H c
    R₀ S N A J₂ Y₁ Z₁ M₁ T₁ D₂ T₂ I₂ A₂ U₂ W₂ l j hB d W₀ U₀ T K U D₁ t P J₃ B₃ C E₃ Q V n₀ n₁ n₂
    W₄ J₀ L₀ hp hpw h₂ hj h₄
  have hy : 0 ≤ R' + L := by unfold R' L selfWRSixR; positivity
  have hh : hB ≤ 1 + 0.60 * g := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨iI, i₂, -, -, im, it, iw, ij, -, iy, iz, hi⟩ :=
    self_os_matched hu hA hs hs' hw hw' hl hα hp.le hpw h₂ hj h₄
  obtain ⟨-, iW, iu, hc⟩ := self_os_recover hu e f α hα hy hh hp
  obtain ⟨-, iq, iv, hq⟩ := self_ak_odd_complete hu e f α hp
  exact ⟨iI, i₂, iu, iy, iq, iv, iW, it, im, iw, ij, iz, os_complete_sum hi hc hq⟩

end HarmonicMap
