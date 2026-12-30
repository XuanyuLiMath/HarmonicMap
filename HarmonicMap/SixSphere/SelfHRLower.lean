module

public import HarmonicMap.SixSphere.SelfCylRound
import HarmonicMap.SixSphere.SelfCylRestrict
import HarmonicMap.SixSphere.SelfCylExtend
import HarmonicMap.SixSphere.SelfCylInner
import HarmonicMap.SixSphere.SelfCylLinear
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Lower round degrees in the first angular mode

III.3 and III.6A.1 of `main.tex`, (DE5). Only angular degree one
contributes to the pairing with a separated first mode. Its height
moments therefore suffice to eliminate every lower round degree.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Moment orthogonality selects the top round degree in angular degree one. -/
theorem self_hr_lower (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {j : ℕ}
    {f : ℝ → ℝ} {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 1)
    {φ : 𝓛} (hp : selfCylProfile e φ (fun z => f z • v))
    (hφ : φ ∈ selfCylRound (j + 1)) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ n : ℕ, n < j → (∫ z, f z * (z ^ n * Real.sqrt (1 - z ^ 2)) ∂ν) = 0) →
      φ ∈ sphericalHarmonic 6 (j + 1) := by
  intro a ν hm
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  refine self_cyl_round_exact hφ ?_
  intro k hk ψ hψ
  obtain ⟨U, hU, hu⟩ := self_cyl_restrict e hψ
  have lift (W : ℝ → 𝓗) (hw : W ∈ selfCylSpan k) :
      ∃ χ : 𝓛, selfCylProfile e χ W ∧ ⟪φ, χ⟫ = 0 := by
    unfold selfCylSpan at hw
    induction hw using Submodule.span_induction with
    | mem W h =>
      obtain ⟨n, i, hni, w, hw, rfl⟩ := h
      obtain ⟨χ, -, hχ⟩ := self_cyl_extend_atom e n hw
      refine ⟨χ, hχ, ?_⟩
      rw [self_cyl_profile_inner hp hχ]
      by_cases hi : 1 = i
      · subst i
        calc
          _ = ∫ z, f z * (z ^ n * Real.sqrt (1 - z ^ 2)) * ⟪v, w⟫ ∂ν := by
            refine integral_congr_ae ?_
            filter_upwards [(self_angular_poles a ha).1] with z hz
            have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
            rw [selfCylAtom, ite_eq_left hz', pow_one, real_inner_smul_left,
              real_inner_smul_right, ← mul_assoc (f z)]
          _ = 0 := by rw [integral_mul_const, hm n (by omega), zero_mul]
      · have ho : ⟪v, w⟫ = 0 :=
          sphericalHarmonic_orthogonalFamily 5 hi ⟨v, hv⟩ ⟨w, hw⟩
        refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
        change ⟪f z • v, selfCylAtom n i w z⟫ = 0
        unfold selfCylAtom
        split
        · rw [real_inner_smul_left, real_inner_smul_right, ho, mul_zero, mul_zero]
        · exact inner_zero_right _
    | zero => exact ⟨0, self_cyl_profile_zero e, inner_zero_right _⟩
    | add W Y _ _ h₁ h₂ =>
      obtain ⟨χ, hχ, hx⟩ := h₁
      obtain ⟨θ, hθ, ht⟩ := h₂
      exact ⟨χ + θ, self_cyl_profile_add hχ hθ, by rw [inner_add_right, hx, ht, add_zero]⟩
    | smul c W _ h =>
      obtain ⟨χ, hχ, hx⟩ := h
      exact ⟨c • χ, self_cyl_profile_smul c hχ, by rw [real_inner_smul_right, hx, mul_zero]⟩
  obtain ⟨χ, hχ, hx⟩ := lift U hU
  rw [self_cyl_profile_inner hp hu, ← self_cyl_profile_inner hp hχ, hx]

end HarmonicMap
