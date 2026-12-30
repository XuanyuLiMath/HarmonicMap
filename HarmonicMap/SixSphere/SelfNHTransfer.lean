module

public import HarmonicMap.Defs.SelfNH
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Normalizing the four odd projections

III.7B.5 of `main.tex`. Use the monic squared norms only after
computing all five integrals. The tail is a difference of squares.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ


/-- Normalization and tail for (EV13), (7B.4) and (7B.5). -/
theorem self_nh_transfer (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (k X Y Z W T l₀ u₀ l₁ u₁ l₂ u₂ w : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν F X Y Z W T →
    k / Real.sqrt (32 / 2079) * Y ∈ Set.Icc l₀ u₀ →
    k / Real.sqrt (32 / 2079 * (216 / 5577)) * Z ∈ Set.Icc l₁ u₁ →
    k / Real.sqrt (2048 / 71454383) * W ∈ Set.Icc l₂ u₂ →
    k ^ 2 * (T - 7 / 6 * X ^ 2 - 2079 / 32 * Y ^ 2 - 429429 / 256 * Z ^ 2 -
      71454383 / 2048 * W ^ 2) ≤ w ^ 2 →
    selfNHTable ν (selfMYRadial F k) l₀ u₀ l₁ u₁ l₂ u₂ w := by
  intro ν h hY hZ hW hw
  obtain ⟨m₁, m₃, m₅, m₇, m⟩ := h
  have hr : ∀ᵐ t ∂ν, 1 - Real.sqrt (1 - t ^ 2) ^ 2 = t ^ 2 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    rw [Real.sq_sqrt ht.le, sub_sub_cancel]
  have h₁ : (∫ z, selfMOOne z * selfMYRadial F k z ∂ν) =
      k / Real.sqrt (6 / 7) * X := by
    rw [← m₁, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    dsimp only [selfMYRadial, selfMOOne]
    ring
  have h₃ : (∫ z, selfMGThree z * selfMYRadial F k z ∂ν) =
      k / Real.sqrt (32 / 2079) * Y := by
    rw [← m₃, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    dsimp only [selfMYRadial, selfMGThree]
    rw [ht]
    ring
  have h₅ : (∫ z, selfMGFive z * selfMYRadial F k z ∂ν) =
      k / Real.sqrt (32 / 2079 * (216 / 5577)) * Z := by
    rw [← m₅, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    dsimp only [selfMYRadial, selfMGFive]
    rw [ht]
    ring
  have h₇ : (∫ z, selfNHSeven z * selfMYRadial F k z ∂ν) =
      k / Real.sqrt (2048 / 71454383) * W := by
    rw [← m₇, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    dsimp only [selfMYRadial, selfNHSeven]
    rw [ht]
    ring
  have hm : (∫ t, selfMYRadial F k t ^ 2 ∂ν) = k ^ 2 * T := by
    rw [← m]
    simp only [selfMYRadial, mul_pow, integral_const_mul]
  rw [selfNHTable, selfNHTail, selfMOTail, h₁, h₃, h₅, h₇, hm]
  refine ⟨hY, hZ, hW, le_trans (le_of_eq ?_) hw⟩
  simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6 / 7),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079 * (216 / 5577)),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2048 / 71454383)]
  ring

end HarmonicMap
