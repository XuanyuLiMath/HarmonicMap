module

public import HarmonicMap.SixSphere.SelfHDAngular
public import HarmonicMap.SixSphere.SelfHDSeries
public import HarmonicMap.SixSphere.SelfHDAdjacent
import Mathlib.Tactic.Linarith

/-!
# Removing the high representatives

III.5B of `main.tex`. Use the full angular identity for (2B.2)
before integrating. The final inequality involves only the original slices
and the retained low projections.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hd_reduce_scalar {r w d d₀ d₁ d₂ d₃ d' : ℝ}
    {p₀ p₁ p₂ p₃ i₀ i₁ R G m b₃ w₁ J q A₀ : ℝ}
    {C X P₀ P₁ P₂ P₃ u v y t l B s Z Y f g k : ℝ}
    (hd : d = d₀ + d₁ + d₂ + d₃ + d')
    (ha : p₀ + (p₁ + r * w₁) + p₂ + i₀ + i₁ + (p₃ + A₀ - R) + G + 11 * b₃ +
      2.13 * m ≤ J + r * q)
    (hl : r * C + X + R ≤
      (w * d₃ + p₃) + (A₀ + w * d') + (P₃ + (u + 2 * v + (y - 2 * t * l))) + B + s + Z)
    (hp : Y + f + 2 * g - 2 * t * k = P₀ + P₁ + P₂ + P₃ + (u + y + 2 * v - 2 * t * l)) :
    (w * d₀ + p₀) + (w * d₁ + p₁ + r * (w₁ + C) + i₁) + (p₂ + w * d₂) + i₀ +
      (P₀ + P₁ + P₂) + X + G + 11 * b₃ + 2.13 * m ≤
      (w * d + J) + (Y + f + 2 * g - 2 * t * k) + r * q + B + s + Z := by
  rw [hd, hp]
  linarith only [ha, hl]

/-- Combine (HT) with the angular estimate and the exact split of the adjacent terms. -/
theorem self_hd_reduce (S₀ : 𝕄) (hv : S₀ᵀ = S₀) (hv₀ : S₀.trace = 0)
    {p : ℝ} (hk : 54 * ‖S₀‖ ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {z : ℝ} (hz : 0 ≤ 1 - z ^ 2)
    {F H D' : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (hh : ContDiffOn ℝ ∞ (homExt H) {0}ᶜ)
    (hproj : ∀ n k, harmonicProj 5 n (fun η => H η k) =
      if n < 4 then 0 else harmonicProj 5 n (fun η => F η k))
    {b X : 𝓑} (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => F η k)
    (hX : ∀ k, ⇑(X k) =ᵐ[σ] fun η => D' η k)
    (J' M' d₁ d P' : 𝔽) (C₃ X₃ B₀ S' R₀ : ℝ) :
    let x := fun i k => harmonicProj 5 i (fun η => F η k)
    let M := fun i => ∑ k, ‖x i k‖ ^ 2
    let j := fun i k => harmonicProj 5 i (fun η => currentOperator F η k)
    let C := fun i => ∑ k, ⟪j i k, x i k⟫
    let A := fun i => (selfModeU i)⁻¹ • ∑ k, degreeStep 5 (i + 1) k (x i k)
    let L := fun i => (selfModeV i)⁻¹ • ∑ k, degreeStep 5 (i - 1) k (x i k)
    let T := (54 : ℝ) • S₀
    let K₀ := 54 * ‖S₀‖
    let B := fun i => degreePart 5 i F
    let Q := fun i j => ∫ η : 𝕋, selfAKTheta T η * ⟪B i η, B j η⟫ ∂σ
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let κ := 1 + 0.10 * z ^ 2
    let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
    let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let D := r * (39.6812 - 9.8865 * z ^ 2)
    let W := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let P := 16 * W + 2 * lam - D + V / 4 - (12.75 * r + 15.13)
    let U := 16 * W - 8 * lam - D - (12.75 * r + 9.73)
    let N := M 1 - ‖A 1‖ ^ 2 - ‖L 1‖ ^ 2
    let P₀ := selfFEPotential z * M 0
    let P₁ := lam * (C 1 - 5 * M 1) - D * M 1 + V * (N + 3 / 4 * ‖A 1‖ ^ 2)
    let P₂ := selfHBAngular p r (C 2) (x 2) (L 4)
    let I₀ := 2 * r * Q 0 2 - Real.sqrt 5 / 3 * V * ⟪A 0, L 2⟫
    let I₁ := 2 * r * Q 1 3 - Real.sqrt 3 / 2 * V * ⟪A 1, L 3⟫
    let P₃ := P * ‖L 3‖ ^ 2 + U * (M 3 - ‖L 3‖ ^ 2)
    let R := 12 * lam * ‖L 4‖ ^ 2 + 100 * r * M 4 + 160 * r * M 5
    let E := fun f : 𝔽 → 𝔽 => ∫ η : 𝕋, gradNormSq (homExt f) η ∂σ
    let Z := fun f : 𝔽 → 𝔽 => ∫ η : 𝕋, ⟪f η, currentOperator f η⟫ ∂σ
    let Y := b - x 0 - x 1 - x 2 - x 3
    let m := ∑ k, ‖Y k‖ ^ 2
    let A₀ := W * (E H - 5 * m) + lam * (Z H - 5 * m) -
      (D + Real.sqrt 20 * K₀ * r + 17.43) * m
    let m' := ∫ η : 𝕋, ‖F η‖ ^ 2 ∂σ
    let h := ∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ ^ 2 ∂σ
    let J := W * (E F - 5 * m') + lam * (Z F - 5 * m') - D * m' + V * (m' - h)
    let q := ∫ η : 𝕋, selfAKTheta T η * ‖F η‖ ^ 2 ∂σ
    let q' := fun i k => harmonicProj 5 i (fun η => D' η k)
    let n := fun i => ∑ k, ‖q' i k‖ ^ 2
    let W' := selfWRBc + 1.14 * s
    let Y' := X - q' 0 - q' 1 - q' 2 - q' 3
    let m₁ := ∑ k, ‖Y' k‖ ^ 2
    let e' := EuclideanSpace.basisFun (Fin 6) ℝ
    let tr := fun H : 𝔽 → 𝔽 => ∫ η : 𝕋,
      (∑ i, (⟪fderiv ℝ (homExt H) η (e' i), e' i⟫ : ℝ)) * ⟪H η, d₁⟫ ∂σ
    let pair := fun i => selfPairRaw i z J' M' d₁ d P' (x i) (x (i + 1)) (q' i) (q' (i + 1))
    let S := M' + P' - (8 : ℝ) • d₁
    let O := selfPairI S Y Y - 2 * z * selfPairI d Y' Y
    let U₁ := 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J'⟫ * ‖F η‖ ^ 2 ∂σ)
    let U₂ := ∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ * ⟪F η, S⟫ ∂σ
    let U₃ := ∫ η : 𝕋, ⟪(η : 𝔽), D' η⟫ * ⟪F η, d⟫ ∂σ
    let m₃ := ∑' i, M (i + 3)
    let m₄ := ∑' i, M (i + 4)
    let G' := 4.42 * r * ‖A 2‖ ^ 2 + 5.6 * ‖A 3‖ ^ 2 + 2 * M 2 + 2 * M 3 + 15.3 * m₄
    let d' := ∫ η : 𝕋, ‖D' η‖ ^ 2 ∂σ
    (∀ k, ⇑(Y k) =ᵐ[σ] fun η => H η k) →
    r * C₃ + X₃ + R ≤ (W' * n 3 + P₃) + (A₀ + W' * m₁) +
      (pair 3 + (1 / 2 * selfModeProduct J' Y Y + 2 * tr H + O)) + B₀ + S' + R₀ →
    (W' * n 0 + P₀) + (W' * n 1 + P₁ + r * (Q 1 1 + C₃) + I₁) + (P₂ + W' * n 2) + I₀ +
      (pair 0 + pair 1 + pair 2) + X₃ + G' + 11 * ‖L 3‖ ^ 2 + 2.13 * m₃ ≤
      (W' * d' + J) + (U₁ + U₂ + 2 * tr F - 2 * z * U₃) + r * q + B₀ + S' + R₀ := by
  intro x M j C A L T K₀ B Q s r κ lam V D W P U N P₀ P₁ P₂ I₀ I₁ P₃ R E Z Y m A₀ m' h J q
    q' n W' Y' m₁ e' tr pair S O U₁ U₂ U₃ m₃ m₄ G' d' hy hl
  have ha := self_hd_angular S₀ hv hv₀ hk hp hp' hz hf hh hproj hb
  have hj := self_hd_adjacent hf hh hb hX z J' M' d₁ d P' hy
  have hd : d' = n 0 + n 1 + n 2 + n 3 + m₁ := (self_ht_mass hX).trans (self_hd_mass hX)
  have hr := hd_reduce_scalar hd ha hl hj
  obtain ⟨h₄, h₃⟩ := self_hd_series hb
  obtain ⟨hu, hv, hw⟩ := self_hd_integrals hb hX J' S d
  have h₁ : m₃ = M 3 + m := h₃
  have h₂ : m₄ = m := h₄
  unfold G' U₁ U₂ U₃
  rw [h₁, h₂, ← hu, ← hv, ← hw]
  exact hr

end HarmonicMap
