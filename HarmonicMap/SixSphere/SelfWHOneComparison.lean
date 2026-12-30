module

public import HarmonicMap.SixSphere.SelfSignedLaw
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-!
# Derivative comparison on the two hemispheres

III.4F.1, (WH4) of `main.tex` lines 15580–15620. Apply the one-sided
fundamental theorem on each side of zero. Only the upper bound on
the derivative needs to be integrable. The two equator values cancel.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wh_one_half {l r : ℝ} (hle : l ≤ r) {F H : ℝ → ℝ}
    (hf : ContinuousOn F (Icc l r)) (hh : ContinuousOn H (Icc l r))
    (hd : ∀ t ∈ Ioo l r, ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ H t) :
    F r - F l ≤ ∫ t in l..r, H t := by
  have h (t) (ht : t ∈ Ioo l r) : HasDerivAt F (deriv F t) t ∧ deriv F t ≤ H t := by
    obtain ⟨d, h₁, h₂⟩ := hd t ht
    rw [h₁.deriv]
    exact ⟨h₁, h₂⟩
  exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hle hf
    (fun t ht => (h t ht).1.hasDerivWithinAt) (hh.integrableOn_Icc) (fun t ht => (h t ht).2)

/-- A continuous primitive vanishing at both poles gives a lower bound for the height integral. -/
theorem self_wh_one_comparison (a : 𝔼) (ha : ‖a‖ = 1) {F G : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hl : F (-1) = 0) (hr : F 1 = 0)
    (hg : ContinuousOn (fun t => (1 - t ^ 2) ^ 2 * G t) (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → ∃ d : ℝ, HasDerivAt F d t ∧
      d ≤ (1 - t ^ 2) ^ 2 * G t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    0 ≤ ∫ z, G z ∂ν := by
  intro ν
  unfold ν
  rw [self_signed_law a ha, self_signed_density]
  apply mul_nonneg (by norm_num)
  have h₁ : (-1 : ℝ) ≤ 0 := by norm_num
  have h₂ : (0 : ℝ) ≤ 1 := zero_le_one
  have sl := Icc_subset_Icc (le_refl (-1 : ℝ)) h₂
  have sr := Icc_subset_Icc h₁ (le_refl (1 : ℝ))
  have left := wh_one_half h₁ (hf.mono sl) (hg.mono sl)
    (fun t ht => hd t ⟨ht.1, ht.2.trans_le h₂⟩ ht.2.ne)
  have right := wh_one_half h₂ (hf.mono sr) (hg.mono sr)
    (fun t ht => hd t ⟨h₁.trans_lt ht.1, ht.2⟩ ht.1.ne')
  have h := add_le_add left right
  rw [intervalIntegral.integral_add_adjacent_intervals
    ((hg.mono sl).intervalIntegrable_of_Icc h₁) ((hg.mono sr).intervalIntegrable_of_Icc h₂),
    hl, hr, sub_zero, zero_sub, add_neg_cancel] at h
  exact h

end HarmonicMap
