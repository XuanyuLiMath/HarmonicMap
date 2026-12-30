module

public import HarmonicMap.SixSphere.SelfOSCharges
public import HarmonicMap.SixSphere.SelfOSFrame
public import HarmonicMap.SixSphere.SelfOCFourLink
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd comparison through angular degree two

III.5E–5F of `main.tex`. Use the same moment vectors for the two
interactions. Return the signed mixed term on the
right and leave the three even payments in (FI25).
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

private theorem os_matched_sum {ν : Measure ℝ} {J J' : ℝ → ℝ}
    {I I₂ P Q g T M W P₀ G d F R L X b δ B Y Z : ℝ}
    (h : ∀ t, J' t = -J t)
    (hi : |I| + (∫ t, J' t ∂ν) + 5 * Y ≤ G + g * Q + P + d * F + 0.7104 * (R + L) * X +
      (0.34 + 0.544 * Real.sqrt (R * L)) * b ^ 2 + (5 + 4 * (-δ) ^ 2 / B) * Y + 2.92 * Z)
    (hj : |I₂| + g * Q + P ≤ g * (T - 5.72 * M) + W + P₀) :
    |I| + |I₂| + 5 * Y ≤ G + P₀ + g * (T - 5.72 * M) + W + d * F + (∫ t, J t ∂ν) +
      0.7104 * (R + L) * X + (0.34 + 0.544 * Real.sqrt (R * L)) * b ^ 2 +
      (5 + 4 * δ ^ 2 / B) * Y + 2.92 * Z := by
  simp_rw [h] at hi
  rw [integral_neg, neg_sq] at hi
  linarith only [hi, hj]

/-- The odd (5E.2) and (OC3) comparisons on the matched singular frame. -/
theorem self_os_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let K := fun t => selfAKTrace (E t) - s t * dslope H 0 t
    let P₀ := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 +
      (selfOHW (r t) - 1) * H t ^ 2 - 24.5 * R₀ t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let U := fun t => selfAKSym (E t)
    let V := fun t => selfAKSkew (E t)
    let B := fun t => selfWRBc + 1.14 * s t
    let C := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let J₁ := fun t => B t * ‖U t - selfAKShift t • S t‖ ^ 2 +
      B t * ‖V t - selfAKShift t • N t‖ ^ 2 +
      selfAKOddBound p (S t) (N t) 0 t + (C - 1.30 * r t) * ‖S t‖ ^ 2 - 0.734 * ‖N t‖ ^ 2
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let J₂ := fun t => 2 * δ * t * ((S t * (selfAKSym (A t))ᵀ).trace +
      (N t * (selfAKSkew (A t))ᵀ).trace)
    let X₁ := fun t => ‖S t‖ ^ 2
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
    let n₀ := 3 / 16 * ‖b₀‖ ^ 2
    let n₁ := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) •
      u ξ ∂μ‖ ^ 2
    let n₂ := degreeMass u 2 - n₀ - n₁
    let W₄ := ∑' i : ℕ, degreeMass u (2 * i + 4)
    let J₀ := 0.507 * s₀ * w + 0.0315 * (s₀ * ℓ) + 3.2 * ‖sphereAverage u‖ ^ 2
    let L₀ := (4.41 - 2.19 * Real.sqrt (w / 0.059) + 2.84 * ℓ) * n₁ +
      (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W₄
    p ≤ 1 → p ^ 2 ≤ 17 * s₀ * w → 0 ≤ n₂ → J₀ + (0.55 + 2.41 * ℓ) * n₀ + L₀ < 0.03460 * s₀ →
    (0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α (Fin.last 6) ^ 2 →
      Integrable I ν ∧ Integrable I₂ ν ∧ Integrable J₁ ν ∧ Integrable P₀ ν ∧
      Integrable M₁ ν ∧ Integrable T₁ ν ∧ Integrable W₂ ν ∧ Integrable J₂ ν ∧
      Integrable X₁ ν ∧ Integrable Y₁ ν ∧ Integrable Z₁ ν ∧
      |∫ t, I t ∂ν| + |∫ t, I₂ t ∂ν| + 5 * (∫ t, Y₁ t ∂ν) ≤
        (∫ t, J₁ t ∂ν) + (∫ t, P₀ t ∂ν) + g * ((∫ t, T₁ t ∂ν) - 5.72 * (∫ t, M₁ t ∂ν)) +
          (∫ t, W₂ t ∂ν) + selfFOH g * (∫ t, ‖W t‖ ^ 2 ∂ν) + (∫ t, J₂ t ∂ν) +
          0.7104 * (R' + L) * (∫ t, X₁ t ∂ν) + (0.34 + 0.544 * Real.sqrt (R' * L)) * ‖S₀‖ ^ 2 +
          (5 + 4 * δ ^ 2 / B') * (∫ t, Y₁ t ∂ν) + 2.92 * (∫ t, Z₁ t ∂ν) := by
  intro m S₀ p B' ι a r Z b₀ π₀ b v β y₀ R' L δ q₀ d₀ F G A₀ D O E H₀ W x y X Y ν s J M I g H c
    R₀ K P₀ S N U V B C J₁ A J₂ X₁ Y₁ Z₁ M₁ T₁ D₂ T₂ I₂ A₂ U₂ W₂ n₀ n₁ n₂ W₄ J₀ L₀ hp hpw h₂ hj h₄
  have hp₀ : 0 ≤ p := by unfold p; positivity
  obtain ⟨hr, hl', hw₁, hw₂, -⟩ := self_os_frame f b₀ (sphereAverage u) hp₀ hp hα h₄
  have hd' : (-δ) ^ 2 ≤ 5.4 * R' * L := by rw [neg_sq]; exact hw₁
  have hd : (-δ) ^ 2 ≤ B' := by rw [neg_sq]; exact hw₂
  obtain ⟨iI, -, -, iJ, ij, ix, iy, iz, hi⟩ :=
    self_os_charges hu hA b v S₀ hs hs' hw hw' hl hr hl' hd' hp hpw h₂ hj hd
  obtain ⟨i₂, iw, im, it, -, -, ip, hq⟩ := self_oc_four_link hu e f b v
  let J' := fun t => 2 * (-δ) * t * ((S t * (selfAKSym (A t))ᵀ).trace +
    (N t * (selfAKSkew (A t))ᵀ).trace)
  have he (t : ℝ) : J' t = -J₂ t := by unfold J' J₂; rw [mul_neg, neg_mul, neg_mul]
  have iJ₂ : Integrable J₂ ν := by
    refine (show Integrable J' ν from ij).neg.congr ?_
    exact ae_of_all _ fun t => by rw [Pi.neg_apply, he, neg_neg]
  exact ⟨iI, i₂, iJ, ip, im, it, iw, iJ₂, ix, iy, iz, os_matched_sum he hi hq⟩

end HarmonicMap
