module

public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Sphere.LadderPolar
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Linarith

/-!
# A summable bound for adjacent angular degrees

III.4C.2, (4C.3) in `main.tex`. Each adjacent pairing is controlled
by the masses of its two input degrees times the length of J.
Summing counts the constant mode once and each positive mode twice.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The adjacent series has a majorant whose sum is given by angular Parseval. -/
theorem self_aw_three_bound {y : 𝕋 → ℝ} (hy : Continuous y) (J : 𝔽) :
    let b := fun n => ‖harmonicProj 5 n y‖ ^ 2
    let B := fun n : ℕ => ‖J‖ * (b n + b (n + 1))
    (∀ n, ‖⟪sphereMul 5 J (harmonicProj 5 n y), harmonicProj 5 (n + 1) y⟫‖ ≤ B n) ∧
      HasSum B (‖J‖ * ((∫ η, y η ^ 2 ∂σ) + ((∫ η, y η ^ 2 ∂σ) - b 0))) := by
  intro b B
  constructor
  · obtain ⟨a, ha, hj⟩ : ∃ a : 𝔽, ‖a‖ = 1 ∧ ‖J‖ • a = J := by
      by_cases hJ : J = 0
      · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hJ]⟩
      · exact ⟨‖J‖⁻¹ • J, norm_smul_inv_norm hJ, smul_inv_smul₀ (norm_ne_zero_iff.mpr hJ) J⟩
    intro n
    let u := harmonicProj 5 n y
    let v := harmonicProj 5 (n + 1) y
    change ‖⟪sphereMul 5 J u, v⟫‖ ≤ ‖J‖ * (‖u‖ ^ 2 + ‖v‖ ^ 2)
    conv_lhs =>
      rw [← hj, sphereMul_smul, real_inner_smul_left, norm_mul, Real.norm_of_nonneg (norm_nonneg J)]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg J)
    refine (mul_le_mul_of_nonneg_right (norm_sphereMul_le ha u) (norm_nonneg v)).trans ?_
    nlinarith only [sq_nonneg ‖u‖, sq_nonneg ‖v‖, sq_nonneg (‖u‖ - ‖v‖)]
  · have h := memLp_of_continuous_sphere hy
    have hs := hasSum_inner_starProjection (h.toLp _) (h.toLp _)
    simp only [← harmonicProj_of_ae_eq h.coeFn_toLp.symm, real_inner_self_eq_norm_sq,
      norm_sq_toLp_eq_integral h, Real.norm_eq_abs, sq_abs] at hs
    have ht := (hasSum_nat_add_iff' 1).mpr hs
    rw [Finset.sum_range_one] at ht
    exact (hs.add ht).mul_left ‖J‖

end HarmonicMap
