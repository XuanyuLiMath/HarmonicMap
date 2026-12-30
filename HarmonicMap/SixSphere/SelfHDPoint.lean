module

public import HarmonicMap.SixSphere.SelfHDEnergy
public import HarmonicMap.SixSphere.SelfHDBound
import Mathlib.Tactic.Linarith

/-!
# The high comparison for the original angular coefficients

III.5B.2 of `main.tex`. At an interior latitude the
discounted spherical series controls both energies of the high field.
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

/-- (HT) with the fourth and fifth projections of the original displacement. -/
theorem self_hd_point (b v : 𝔽) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1)
    {K₀ : ℝ} (hk : K₀ ≤ 7.114)
    {F D : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    {x X : 𝓑} (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => F η k)
    (hX : ∀ k, ⇑(X k) =ᵐ[σ] fun η => D η k) :
    let q := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let Q := fun i k => harmonicProj 5 i (fun η : 𝕋 => D η k)
    let y := x - q 0 - q 1 - q 2 - q 3
    let Y := X - Q 0 - Q 1 - Q 2 - Q 3
    let r := Real.sqrt (1 - z ^ 2)
    let S := ∑' n, ((∑ k, ‖Q (n + 4) k‖ ^ 2) +
      sphericalEigenvalue 5 (n + 4) * (∑ k, ‖q (n + 4) k‖ ^ 2)) / (1 - z ^ 2)
    ∃ H : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt H) {0}ᶜ ∧
      (∀ k, ⇑(y k) =ᵐ[σ] fun η => H η k) ∧
      (∀ n k, harmonicProj 5 n (fun η => H η k) = if n < 4 then 0 else q n k) ∧
      let t := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
      let s := 1 - z ^ 2
      let w := z ^ 2
      let d₁ := selfPairDOne b v z
      let Dd := selfPairD b v z
      let M := (63.75 * (1 + 0.10 * w) * r) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
      let J := selfWJCoeffB r • b + selfWJCoeffV r • v
      let K := 114.3 - 171.5 * r + 143 * s
      let A := ∑ k, ‖y k‖ ^ 2
      let V := ∑ k, ‖Y k‖ ^ 2
      let E := ∫ η : 𝕋, gradNormSq (homExt H) η ∂σ
      let e := EuclideanSpace.basisFun (Fin 6) ℝ
      let I := ∫ η : 𝕋, (∑ i, (⟪fderiv ℝ (homExt H) η (e i), e i⟫ : ℝ)) * ⟪H η, d₁⟫ ∂σ
      let G := selfPairI (M - (5 : ℝ) • d₁) y y -
        z * selfModeInteraction 0 (-Dd) Dd y Y
      let L := (selfModeV 4)⁻¹ • ∑ l, degreeStep 5 3 l (q 4 l)
      let U := ∫ η : 𝕋, ⟪H η, currentOperator H η⟫ ∂σ
      let k := 1 + 0.10 * w
      let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
      let A₀ := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
        1.14 * (1 - 7 * w)
      let D₀ := r * (39.6812 - 9.8865 * w)
      (K + 7.68 * t / s) * (∑ l, ‖q 4 l‖ ^ 2) +
        (12 * lam * ‖L‖ ^ 2 + 100 * r * (∑ l, ‖q 4 l‖ ^ 2) + 160 * r * (∑ l, ‖q 5 l‖ ^ 2)) ≤
        (A₀ * (E - 5 * A) + lam * (U - 5 * A) - (D₀ + Real.sqrt 20 * K₀ * r + 17.43) * A) +
        (selfWRBc + 1.14 * s) * V + t * S + (1 / 2 * selfModeProduct J y y + 2 * I + G) := by
  intro q Q y Y r S
  have hz' : 0 < 1 - z ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr
    (abs_lt.mpr hz))
  have hr : 0 < r := Real.sqrt_pos.2 hz'
  have hr₂ : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz'.le
  have hr' : r ≤ 1 := by nlinarith only [hr₂, sq_nonneg z]
  obtain ⟨H, hH, hy, hp, hsum⟩ := self_hd_energy hf hx hX (1 - z ^ 2)
  refine ⟨H, hH, hy, hp, ?_⟩
  have h₀ (n) (hn : n < 4) (k) : harmonicProj 5 n (fun η => H η k) = 0 := by
    rw [hp, ite_eq_left hn]
  have hs : S = ((∑ k, ‖Y k‖ ^ 2) + ∫ η : 𝕋, gradNormSq (homExt H) η ∂σ) / r ^ 2 := by
    rw [hr₂]
    exact hsum.tsum_eq
  have h := self_hd_bound b v hr hr' hk (show z ^ 2 = 1 - r ^ 2 by rw [hr₂]; ring)
    hH h₀ hy Y hs
  have h₄ (k) : harmonicProj 5 4 (fun η => H η k) = q 4 k := by
    rw [hp, ite_eq_right (by decide : ¬ (4 : ℕ) < 4)]
  have h₅ (k) : harmonicProj 5 5 (fun η => H η k) = q 5 k := by
    rw [hp, ite_eq_right (by decide : ¬ (5 : ℕ) < 4)]
  dsimp only at h
  simp only [h₄, h₅, hr₂] at h
  exact h

end HarmonicMap
