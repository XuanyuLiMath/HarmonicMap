module

public import HarmonicMap.SixSphere.SelfHDReduce
public import HarmonicMap.SixSphere.SelfHDMoments

/-!
# The low angular terms after the high estimate

III.5B of `main.tex`. Replace projections by their vector and
matrix moments. Keep the degree-two form before derivative adjustment.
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

/-- Apply the high comparison and retain the three low adjacent pairings. -/
theorem self_hd_install (S₀ : 𝕄) (hv : S₀ᵀ = S₀) (hv₀ : S₀.trace = 0)
    {p : ℝ} (hk : 54 * ‖S₀‖ ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {z : ℝ} (hz : 0 ≤ 1 - z ^ 2)
    {F H D' : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (hd : Continuous fun η : 𝕋 => D' η)
    (hh : ContDiffOn ℝ ∞ (homExt H) {0}ᶜ)
    (hproj : ∀ n k, harmonicProj 5 n (fun η => H η k) =
      if n < 4 then 0 else harmonicProj 5 n (fun η => F η k))
    {b X : 𝓑} (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => F η k)
    (hX : ∀ k, ⇑(X k) =ᵐ[σ] fun η => D' η k)
    (β v : 𝔽) (odd : Bool) (X₃ B₀ S' R₀ : ℝ) :
    let r' := Real.sqrt (1 - z ^ 2)
    let J' := selfWJCoeffB r' • β + selfWJCoeffV r' • v
    let M' := (63.75 * (1 + 0.10 * z ^ 2) * r') • ((0.74 : ℝ) • β - (4.25 : ℝ) • v)
    let d₁ := selfPairDOne β v z
    let d := selfPairD β v z
    let P' := selfPairP β v z
    let x := fun i k => harmonicProj 5 i (fun η => F η k)
    let M := fun i => ∑ k, ‖x i k‖ ^ 2
    let L := fun i => (selfModeV i)⁻¹ • ∑ k, degreeStep 5 (i - 1) k (x i k)
    let T := (54 : ℝ) • S₀
    let K₀ := 54 * ‖S₀‖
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
    let P₃ := P * ‖L 3‖ ^ 2 + U * (M 3 - ‖L 3‖ ^ 2)
    let R := 12 * lam * ‖L 4‖ ^ 2 + 100 * r * M 4 + 160 * r * M 5
    let E := fun f : 𝔽 → 𝔽 => ∫ η : 𝕋, gradNormSq (homExt f) η ∂σ
    let Z := fun f : 𝔽 → 𝔽 => ∫ η : 𝕋, ⟪f η, currentOperator f η⟫ ∂σ
    let Y := b - x 0 - x 1 - x 2 - x 3
    let m := ∑ k, ‖Y k‖ ^ 2
    let A₀ := W * (E H - 5 * m) + lam * (Z H - 5 * m) -
      (D + Real.sqrt 20 * K₀ * r + 17.43) * m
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
    let C₃ := if odd then 150 * ‖L 3‖ ^ 2 + 100 * (M 3 - ‖L 3‖ ^ 2) else 155 * M 3
    let m₃ := ∑' i, M (i + 3)
    (∀ k, ⇑(Y k) =ᵐ[σ] fun η => H η k) →
    r * C₃ + X₃ + R ≤ (W' * n 3 + P₃) + (A₀ + W' * m₁) +
      (pair 3 + (1 / 2 * selfModeProduct J' Y Y + 2 * tr H + O)) + B₀ + S' + R₀ →
    selfHDMean F D' z + selfHDOne F D' z T odd + selfHDTwo F D' z p + selfHDMixed F z T +
      (pair 0 + pair 1 + pair 2) + X₃ + selfHDHigh F z + 11 * ‖L 3‖ ^ 2 + 2.13 * m₃ ≤
      selfHDTrial F D' z + selfHDInteraction F D' z β v + r * q + B₀ + S' + R₀ := by
  intro r' J' M' d₁ d P' x M L T K₀ s r κ lam V D W P U
    P₃ R E Z Y m A₀ q q' n W' Y' m₁ e' tr pair S O C₃ m₃ hy hl
  let j := fun i k => harmonicProj 5 i (fun η => currentOperator F η k)
  let C := fun i => ∑ k, ⟪j i k, x i k⟫
  let A := fun i => (selfModeU i)⁻¹ • ∑ k, degreeStep 5 (i + 1) k (x i k)
  let B := fun i => degreePart 5 i F
  let Q := fun i j => ∫ η : 𝕋, selfAKTheta T η * ⟪B i η, B j η⟫ ∂σ
  let N := M 1 - ‖A 1‖ ^ 2 - ‖L 1‖ ^ 2
  let P₀ := selfFEPotential z * M 0
  let P₁ := lam * (C 1 - 5 * M 1) - D * M 1 + V * (N + 3 / 4 * ‖A 1‖ ^ 2)
  let P₂ := selfHBAngular p r (C 2) (x 2) (L 4)
  let I₀ := 2 * r * Q 0 2 - Real.sqrt 5 / 3 * V * ⟪A 0, L 2⟫
  let I₁ := 2 * r * Q 1 3 - Real.sqrt 3 / 2 * V * ⟪A 1, L 3⟫
  have cf := continuous_sphere_restrict hf.continuousOn
  have h₀ : selfHDMean F D' z = W' * n 0 + P₀ := by
    have hm : M 0 = ‖∫ η : 𝕋, F η ∂σ‖ ^ 2 := (self_hd_zero cf).1
    have hn : n 0 = ‖∫ η : 𝕋, D' η ∂σ‖ ^ 2 := (self_hd_zero hd).1
    unfold P₀
    rw [hn, hm]
    rfl
  have h₁ : selfHDOne F D' z T odd = W' * n 1 + P₁ + r * (Q 1 1 + C₃) + I₁ :=
    (self_hd_linear hf hd z T odd).symm
  have h₂ : selfHDTwo F D' z p = P₂ + W' * n 2 := rfl
  have h₃ : selfHDMixed F z T = I₀ := (self_hd_mixed cf z T).symm
  rw [h₀, h₁, h₂, h₃]
  exact self_hd_reduce S₀ hv hv₀ hk hp hp' hz hf hh hproj hb hX J' M' d₁ d P' C₃ X₃ B₀ S' R₀ hy hl

end HarmonicMap
