module

public import HarmonicMap.SixSphere.SelfHDMeanData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two mean densities in the original coordinates

III.5B.1, III.5C.3 and III.5D.2 of `main.tex`. The even height
component gives the signed pairing of (SC3). In the odd component
retain the difference between the exact and rounded kinetic rates.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The even height form and the signed lowering term of (SC3). -/
theorem self_hd_mean_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝕄) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let Z := fun t (w : 𝔽) => B (Real.sqrt (s t) • w) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
    let C := fun t => (1 / 2 : ℝ) • (G t + G (-t))
    let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C t - F t)
    let W := fun t => -Real.sqrt 5 / 3 * (30.15375 * s t - 3.2385 * s t ^ 2 -
      0.14025 * s t ^ 3) * ⟪F t, Y t⟫
    let q₀ := fun t w => J (u (Z t w)) - w
    let d₀ := fun t w => J (conformalField u a (Z t w))
    let U₀ := fun t w => (1 / 2 : ℝ) • (q₀ t w + (1 : ℝ) • q₀ (-t) w)
    let U₁ := fun t w => (1 / 2 : ℝ) • (d₀ t w - (1 : ℝ) • d₀ (-t) w)
    Integrable (fun t => selfHDMean (U₀ t) (U₁ t) t) ν ∧
      Integrable (fun t => selfHDMixed (U₀ t) t T) ν ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        selfHDMean (U₀ t) (U₁ t) t = selfFEForm selfWRBc t ‖X t‖ ‖F t‖ ∧
        selfHDMixed (U₀ t) t T = 2 * Real.sqrt (s t) *
          (∫ η : 𝕋, selfAKTheta T η * ⟪F t, degreePart 5 2 (U₀ t) η⟫ ∂σ) + W t := by
  intro B a ν s Z J V G N F X C Y W q₀ d₀ U₀ U₁
  obtain ⟨im, iq, h⟩ := self_hd_mean_data hu e f 1 T
  refine ⟨im, iq, fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h t ht
  have hF : (∫ η : 𝕋, U₀ t η ∂σ) = F t := by
    refine h₁.trans ?_
    rw [one_smul]
    ext i
    change 1 / 2 * (V t i + V (-t) i) = (V t i + V (-t) i) / 2
    ring
  have hX : (∫ η : 𝕋, U₁ t η ∂σ) = X t := by
    refine h₂.trans ?_
    rw [one_smul]
    ext i
    change 1 / 2 * (N t i - N (-t) i) = (N t i - N (-t) i) / 2
    ring
  have hc : (∫ η : 𝕋, ⟪(η : 𝔽), U₀ t η⟫ • (η : 𝔽) ∂σ) = C t := by
    refine h₃.trans ?_
    rw [one_smul]
  constructor
  · simp only [selfHDMean, selfFEForm, hF, hX]
  · simp only [selfHDMixed, hF, hc, W, Y, s, neg_div, neg_mul, sub_eq_add_neg]

/-- The odd height form covers the rounded kinetic density and matches (OC1) exactly. -/
theorem self_hd_mean_odd {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝕄) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let q₀ := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d₀ := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q₀ t w + (-1 : ℝ) • q₀ (-t) w)
    let G := fun t w => (1 / 2 : ℝ) • (d₀ t w - (-1 : ℝ) • d₀ (-t) w)
    let H₀ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun i => (H₀ t i - H₀ (-t) i) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let G₅ := fun t => degreePart 5 2 (F t)
    let V₅ := fun t => 30.15375 * s t - 3.2385 * s t ^ 2 - 0.14025 * s t ^ 3
    let A₅ := fun t => ∫ η : 𝕋, selfAKTheta T η * ⟪W t, G₅ t η⟫ ∂σ
    let U₅ := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) •
      (∫ η : 𝕋, ⟪(η : 𝔽), F t η⟫ • (η : 𝔽) ∂σ) - ∫ η : 𝕋, F t η ∂σ)
    let I₅ := fun t => 2 * r t * A₅ t - Real.sqrt 5 / 3 * V₅ t * ⟪W t, U₅ t⟫
    let H₅ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let D₀ := fun t => WithLp.toLp 2 (fun i => (H₅ t i + H₅ (-t) i) / 2)
    let V₀ := fun t => (6.3536 + 1.14 * s t) * ‖D₀ t‖ ^ 2 + selfFEPotential t * ‖W t‖ ^ 2
    Integrable (fun t => selfHDMean (F t) (G t) t) ν ∧
      Integrable (fun t => selfHDMixed (F t) t T) ν ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        V₀ t ≤ selfHDMean (F t) (G t) t ∧ selfHDMixed (F t) t T = I₅ t ∧
        selfHDMean (F t) (G t) t = V₀ t + (selfWRBc - 6.3536) * ‖D₀ t‖ ^ 2 := by
  intro ι a r Z q₀ d₀ F G H₀ W ν s G₅ V₅ A₅ U₅ I₅ H₅ D₀ V₀
  obtain ⟨im, iq, h⟩ := self_hd_mean_data hu e f (-1) T
  refine ⟨im, iq, fun t ht => ?_⟩
  obtain ⟨h₁, h₂, -⟩ := h t ht
  have hF : (∫ η : 𝕋, F t η ∂σ) = W t := by
    refine h₁.trans ?_
    rw [neg_one_smul, ← sub_eq_add_neg]
    ext i
    change 1 / 2 * (H₀ t i - H₀ (-t) i) = (H₀ t i - H₀ (-t) i) / 2
    ring
  have hD : (∫ η : 𝕋, G t η ∂σ) = D₀ t := by
    refine h₂.trans ?_
    rw [neg_one_smul, sub_neg_eq_add]
    ext i
    change 1 / 2 * (H₅ t i + H₅ (-t) i) = (H₅ t i + H₅ (-t) i) / 2
    ring
  have hm : selfHDMean (F t) (G t) t = V₀ t + (selfWRBc - 6.3536) * ‖D₀ t‖ ^ 2 := by
    rw [selfHDMean, hF, hD]
    unfold V₀ s
    ring
  refine ⟨?_, ?_, hm⟩
  · rw [hm]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num [selfWRBc]) (sq_nonneg _))
  · simp only [selfHDMixed, I₅, A₅, U₅, G₅, r, V₅, s, hF]

end HarmonicMap
