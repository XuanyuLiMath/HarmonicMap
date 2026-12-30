module

public import HarmonicMap.Defs.SelfLE
public import HarmonicMap.SixSphere.SelfWRBessel
import HarmonicMap.SixSphere.SelfFEProjection
import HarmonicMap.SixSphere.SelfZonalParseval
import HarmonicMap.SixSphere.SelfZonalParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial energy after removing the two low even modes

III.6B.1 of `main.tex`, (EV3). The quadratic mode contributes its exact
energy, and the remaining even modes start at eigenvalue 36.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The degree-four gap with the degree-two energy retained separately. -/
theorem self_lh_gap (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, F (-t) = F t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    36 * (∫ t, (F t - selfLEProj ν F t) ^ 2 ∂ν) + 14 * (selfZonalCoeff ν F 2) ^ 2 ≤
      ∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν := by
  intro ν
  let m := ∫ t, F t ∂ν
  let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * F t ∂ν)
  let f := fun t => F t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)
  have cf : ContinuousOn f (Icc (-1) 1) := by
    unfold f
    fun_prop
  have ef (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : f (-t) = f t := by
    unfold f
    rw [he t ht, neg_sq]
  have eq (t : ℝ) : F t - selfLEProj ν F t = f t := by
    unfold selfLEProj f m b
    ring
  simp_rw [eq]
  obtain ⟨-, h₀, h₂, h₄⟩ := self_fe_projection a ha hf
  change selfZonalCoeff ν f 0 = 0 at h₀
  change selfZonalCoeff ν f 2 = 0 at h₂
  change ∀ j, 4 ≤ j → selfZonalCoeff ν f j = selfZonalCoeff ν F j at h₄
  obtain ⟨L, hL, hle⟩ := self_wr_bessel a ha hf hD hd
  have hs := ((self_zonal_parseval a ha cf).mul_left 36).add
    (hasSum_ite_eq (2 : ℕ) (14 * selfZonalCoeff ν F 2 ^ 2))
  refine le_trans (hasSum_le ?_ hs hL) hle
  intro j
  change 36 * selfZonalCoeff ν f j ^ 2 + (if j = 2 then 14 * selfZonalCoeff ν F 2 ^ 2 else 0) ≤
    selfWRLambda j * selfZonalCoeff ν F j ^ 2
  by_cases hj : 4 ≤ j
  · rw [ite_eq_right (show j ≠ 2 by omega), add_zero, h₄ j hj]
    have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold selfWRLambda
    linarith only [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j : ℝ) + 9 by positivity)]
  by_cases h : j = 2
  · subst j
    norm_num [h₂, selfWRLambda]
  have hz : selfZonalCoeff ν f j = 0 := by
    by_cases h' : j = 0
    · exact h' ▸ h₀
    · exact (self_zonal_even a ha ef j (by rw [Nat.odd_iff]; omega)).1
  rw [hz, ite_eq_right h, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  unfold selfWRLambda
  positivity

end HarmonicMap
