module

public import HarmonicMap.SixSphere.SelfHTHigh
public import HarmonicMap.SixSphere.SelfHTInternal
public import HarmonicMap.SixSphere.SelfHTCubicInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Proof of the high angular estimate (HT)

III.5B.2 of `main.tex`. Combine the ordinary potential of (W7), the spherical
derivative and the signed internal terms. Keep the three amounts
used by the quadratic multiplier and the rotation at degree four.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem ht_tail_collect {H X D G F B I W : ℝ}
    (hd : 0 ≤ D) (hb : 6.35 ≤ B)
    (h : H ≤ X + G + (6.35 + F) * D + I) {T : ℝ} (hw : X + T ≤ W) :
    H + T ≤ W + (B + F) * D + G + I := by
  linarith only [h, hw, mul_le_mul_of_nonneg_right hb hd]

/-- The high comparison on an interior latitude after integrating by parts.
Here C represents the radial derivative, and R is the signed skew pairing. -/
theorem self_ht_tail (b v : 𝔽) {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {K₀ : ℝ} (hk : K₀ ≤ 7.114)
    (hz : z ^ 2 = 1 - r ^ 2) {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb : ∀ n < 4, ∀ k : Fin 6, harmonicProj 5 n (fun η => B η k) = 0)
    {Y : Fin 6 → 𝓛} (hy : ∀ k, ⇑(Y k) =ᵐ[σ] fun η => B η k) (C : Fin 6 → 𝓛) :
    let t := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let s := r ^ 2
    let x := 1 - s
    let d₁ := (8 + 1.5 * x) • b + (8 : ℝ) • v
    let Dd := (13 + 6 * x) • b + (16 : ℝ) • v
    let M := (63.75 * r * (1 + 0.10 * x)) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let K := 114.3 - 171.5 * r + 143 * s
    let A := ∑ k, ‖Y k‖ ^ 2
    let D := ∑ k, ‖C k‖ ^ 2
    let E := ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let I := ∫ η : 𝕋, (∑ i, (⟪fderiv ℝ (homExt B) η (e i), e i⟫ : ℝ)) * ⟪B η, d₁⟫ ∂σ
    let P := 1 / 2 * selfModeProduct J Y Y +
      ⟪selfModeContract Y, selfModeAxis (M - (5 : ℝ) • d₁) Y⟫
    let R := z * selfModeInteraction 0 (-Dd) Dd Y C
    let X := fun n l => harmonicProj 5 n (fun η => B η l)
    let L := (selfModeV 4)⁻¹ • ∑ l, degreeStep 5 3 l (X 4 l)
    let U := ∫ η : 𝕋, ⟪B η, currentOperator B η⟫ ∂σ
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let A₀ := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let D₀ := r * (39.6812 - 9.8865 * x)
    (K + 7.68 * t / s) * A + (2.35 + t / s) * D +
      (12 * lam * ‖L‖ ^ 2 + 100 * r * (∑ l, ‖X 4 l‖ ^ 2) + 160 * r * (∑ l, ‖X 5 l‖ ^ 2)) ≤
      (A₀ * (E - 5 * A) + lam * (U - 5 * A) - (D₀ + Real.sqrt 20 * K₀ * r + 17.43) * A) +
      (selfWRBc + 1.14 * s + t / s) * D + t / s * E + (P + 2 * I - R) := by
  intro t s x d₁ Dd M J K A D E e I P R X L U k lam A₀ D₀
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have h₀ : 6.35 ≤ selfWRBc + 1.14 * s := by
    have hs : 0 ≤ s := sq_nonneg _
    linarith only [hs, (by norm_num [selfWRBc] : (6.35 : ℝ) ≤ selfWRBc)]
  refine ht_tail_collect hD h₀ (self_ht_internal b v hr hr' hz hB hb hy C) ?_
  have h := self_ht_high hr.le hr' hk hB hb
  dsimp only at h
  rw [self_ht_mass hy, add_assoc (_ * _ : ℝ) (_ + _) (_ * _)] at h
  exact h

end HarmonicMap
