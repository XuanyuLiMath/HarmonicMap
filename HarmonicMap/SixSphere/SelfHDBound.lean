module

public import HarmonicMap.SixSphere.SelfHTTail
public import HarmonicMap.SixSphere.SelfHTTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spending the spherical series in the high modes

III.5B.2 of `main.tex`. Keep the fourth mass for the
cubic interaction. Leave the multiplier and rotation costs explicit.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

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

private theorem hd_cost {t s r A D E W H X Y I P R S : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hm : H ≤ A) (hd : 0 ≤ D)
    (hr : s = r ^ 2) (he : S = (D + E) / s)
    (h : (114.3 - 171.5 * r + 143 * s + 7.68 * t / s) * A + (2.35 + t / s) * D + W ≤
      X + (Y + t / s) * D + t / s * E + (P + 2 * I - R)) :
    (114.3 - 171.5 * r + 143 * s + 7.68 * t / s) * H + W ≤
      X + Y * D + t * S + (P + 2 * I - R) := by
  have hk : 0 ≤ 114.3 - 171.5 * r + 143 * s := by
    rw [hr]
    linarith only [sq_nonneg (286 * r - 171.5)]
  have hp := mul_le_mul_of_nonneg_right
    (show (0 : ℝ) ≤ 2.35 + t / s by positivity) hd
  have hq := mul_le_mul_of_nonneg_left hm
    (add_nonneg hk (show 0 ≤ 7.68 * t / s by positivity))
  rw [he]
  simp only [div_eq_mul_inv] at h hq hp ⊢
  linarith only [h, hq, hp]

/-- The high estimate using the spherical series and the transferred signed term. -/
theorem self_hd_bound (b v : 𝔽) {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {K₀ : ℝ} (hk : K₀ ≤ 7.114)
    (hz : z ^ 2 = 1 - r ^ 2) {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb : ∀ n < 4, ∀ k : Fin 6, harmonicProj 5 n (fun η => B η k) = 0)
    {Y : Fin 6 → 𝓛} (hy : ∀ k, ⇑(Y k) =ᵐ[σ] fun η => B η k) (C : 𝓑) {S : ℝ}
    (hs : S = ((∑ k, ‖C k‖ ^ 2) + ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) / r ^ 2) :
    let t := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let s := r ^ 2
    let x := z ^ 2
    let d₁ := selfPairDOne b v z
    let Dd := selfPairD b v z
    let M := (63.75 * (1 + 0.10 * x) * r) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let K := 114.3 - 171.5 * r + 143 * s
    let A := ∑ k, ‖Y k‖ ^ 2
    let D := ∑ k, ‖C k‖ ^ 2
    let E := ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let I := ∫ η : 𝕋, (∑ i, (⟪fderiv ℝ (homExt B) η (e i), e i⟫ : ℝ)) * ⟪B η, d₁⟫ ∂σ
    let G := selfPairI (M - (5 : ℝ) • d₁) Y Y -
      z * selfModeInteraction 0 (-Dd) Dd Y C
    let X := fun n l => harmonicProj 5 n (fun η => B η l)
    let L := (selfModeV 4)⁻¹ • ∑ l, degreeStep 5 3 l (X 4 l)
    let U := ∫ η : 𝕋, ⟪B η, currentOperator B η⟫ ∂σ
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let A₀ := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let D₀ := r * (39.6812 - 9.8865 * x)
    (K + 7.68 * t / s) * (∑ l, ‖X 4 l‖ ^ 2) +
      (12 * lam * ‖L‖ ^ 2 + 100 * r * (∑ l, ‖X 4 l‖ ^ 2) + 160 * r * (∑ l, ‖X 5 l‖ ^ 2)) ≤
      (A₀ * (E - 5 * A) + lam * (U - 5 * A) - (D₀ + Real.sqrt 20 * K₀ * r + 17.43) * A) +
      (selfWRBc + 1.14 * s) * D + t * S + (1 / 2 * selfModeProduct J Y Y + 2 * I + G) := by
  intro t s x d₁ Dd M J K A D E e I G X L U k lam A₀ D₀
  have hm : (∑ l, ‖X 4 l‖ ^ 2) ≤ A := by
    have hm := (self_ht_high_mass hB hb).1
    rw [self_ht_mass hy] at hm
    simpa only [Finset.sum_singleton] using
      sum_le_hasSum {0} (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hm
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ t := by unfold t; positivity
  have h := self_ht_tail b v hr hr' hk hz hB hb hy C
  dsimp only at h
  rw [← hz, show 63.75 * r * (1 + 0.10 * z ^ 2) =
    63.75 * (1 + 0.10 * z ^ 2) * r by ring] at h
  have hh := hd_cost ht (sq_nonneg r) hm hd rfl hs h
  unfold G selfPairI
  rw [show 1 / 2 * selfModeProduct J Y Y + 2 * I +
      (⟪selfModeContract Y, selfModeAxis (M - (5 : ℝ) • d₁) Y⟫ -
        z * selfModeInteraction 0 (-Dd) Dd Y C) =
    1 / 2 * selfModeProduct J Y Y + ⟪selfModeContract Y, selfModeAxis (M - (5 : ℝ) • d₁) Y⟫ +
      2 * I - z * selfModeInteraction 0 (-Dd) Dd Y C by ring]
  exact hh

end HarmonicMap
