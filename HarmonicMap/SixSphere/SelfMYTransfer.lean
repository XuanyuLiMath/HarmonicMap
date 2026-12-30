module

public import HarmonicMap.Defs.SelfMY
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfLRMass
import HarmonicMap.SixSphere.SelfMYZonal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From monic moments to the radial table

III.7B.2 of `main.tex`, (7B.1). Normalize the first two nonconstant
even modes and subtract all three squared coefficients from the total
mass to estimate the last column.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Transfer signed coefficient intervals and a squared remainder bound to the scaled profile. -/
theorem self_my_transfer (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ} (hf : Continuous F)
    (k X Y Z T l₀ u₀ l₁ u₁ l₂ u₂ w : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν F X Y Z T →
    k * X ∈ Set.Icc l₀ u₀ →
    k * Real.sqrt (147 / 4) * Y ∈ Set.Icc l₁ u₁ →
    k * Real.sqrt (99099 / 128) * Z ∈ Set.Icc l₂ u₂ →
    k ^ 2 * (T - X ^ 2 - 147 / 4 * Y ^ 2 - 99099 / 128 * Z ^ 2) ≤ w ^ 2 →
    selfMYTable ν (selfMYRadial F k) l₀ u₀ l₁ u₁ l₂ u₂ w := by
  intro ν h hX hY hZ hw
  obtain ⟨m₀, m₂, m₄, m⟩ := h
  have hr : ∀ᵐ t ∂ν, 1 - Real.sqrt (1 - t ^ 2) ^ 2 = t ^ 2 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    rw [Real.sq_sqrt ht.le, sub_sub_cancel]
  have h₀ : selfLLCoeff ν (selfMYRadial F k) 0 = k * X := by
    rw [selfLLCoeff, ← m₀, ← integral_const_mul]
    simp only [selfZonal, selfMYRadial, one_smul]
  have h₂ : selfLLCoeff ν (selfMYRadial F k) 2 = k * Real.sqrt (147 / 4) * Y := by
    rw [selfLLCoeff, ← m₂, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    rw [smul_eq_mul, selfMYRadial, (self_my_zonal t).1, ht]
    ring
  have h₄ : selfLLCoeff ν (selfMYRadial F k) 4 = k * Real.sqrt (99099 / 128) * Z := by
    rw [selfLLCoeff, ← m₄, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    rw [smul_eq_mul, selfMYRadial, (self_my_zonal t).2, ht]
    ring
  have hc : Continuous (selfMYRadial F k) :=
    continuous_const.mul (hf.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  have hm : (∫ t, ‖selfMYRadial F k t‖ ^ 2 ∂ν) = k ^ 2 * T := by
    rw [← m]
    simp only [selfMYRadial, Real.norm_eq_abs, sq_abs, mul_pow, integral_const_mul]
  rw [selfMYTable, h₀, h₂, h₄]
  refine ⟨hX, hY, hZ, ?_⟩
  rw [self_lr_mass a ha hc.continuousOn, h₀, h₂, h₄, add_comm] at hm
  refine (eq_sub_of_add_eq hm).trans_le (le_trans (le_of_eq ?_) hw)
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 147 / 4),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99099 / 128)]
  ring

end HarmonicMap
