module

public import HarmonicMap.SixSphere.SelfWHProfile
public import HarmonicMap.SixSphere.SelfWHRaise
import Mathlib.Tactic.Linarith

/-!
# Round degrees and adjacent projections of the zonal modes

III.4A.1 and III.4A.4, `main.tex` lines 13682–13698 and 13863–13912.
The sharp lowering bound is attained because the preceding raising
step already has the full zonal coefficient.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem wh_next {a : 𝔼} (ha : ‖a‖ = 1) (j : ℕ) {p q : 𝓛}
    (hp : p ∈ sphericalHarmonic 6 j) (hn : ‖p‖ ^ 2 = 1) (hn' : ‖q‖ ^ 2 = 1)
    (hu : dirStep 6 (j + 1) a p = selfZonalC j • q) :
    q ∈ sphericalHarmonic 6 (j + 1) ∧ dirStep 6 j a q = selfZonalC j • p := by
  have hq : q ∈ sphericalHarmonic 6 (j + 1) := by
    apply ((sphericalHarmonic 6 (j + 1)).smul_mem_iff (self_zonal_c_pos j).ne').mp
    rw [← hu]
    exact dirStep_mem _ _ _
  refine ⟨hq, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  have hc : ⟪dirStep 6 j a q, p⟫ = selfZonalC j := by
    rw [inner_dirStep_left _ _ _ hp, ← sphereMul_symm, real_inner_comm,
      ← inner_dirStep_left _ _ _ hq, hu,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hn', mul_one]
  have hl := self_wh_lower ha j hq
  rw [hn'] at hl
  have h : ‖dirStep 6 j a q - selfZonalC j • p‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hc, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hn]
    linarith only [hl]
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

/-- An orthonormal zonal family in the actual round eigenspaces. -/
theorem self_wh_zonal (a : 𝔼) (ha : ‖a‖ = 1) :
    ∃ P : ℕ → 𝓛, (∀ j, ⇑(P j) =ᵐ[μ] fun ξ => selfZonal j ⟪(ξ : 𝔼), a⟫) ∧
      (∀ j, ‖P j‖ ^ 2 = 1) ∧ sphericalHarmonic 6 0 = Submodule.span ℝ {P 0} ∧
      (∀ j, sphereMul 6 a (P j) = selfZonalC j • P (j + 1) +
        selfZonalLower j • P (j - 1)) ∧
      (∀ j, P j ∈ sphericalHarmonic 6 j) ∧
      (∀ j, dirStep 6 (j + 1) a (P j) = selfZonalC j • P (j + 1)) ∧
      ∀ j, dirStep 6 j a (P (j + 1)) = selfZonalC j • P j := by
  obtain ⟨P, he, hn, h₀, hs⟩ := self_wh_profile a ha
  have h (j : ℕ) : P j ∈ sphericalHarmonic 6 j ∧
      dirStep 6 (j + 1) a (P j) = selfZonalC j • P (j + 1) := by
    induction j with
    | zero =>
      have hp : P 0 ∈ sphericalHarmonic 6 0 := by
        rw [h₀]
        exact Submodule.mem_span_singleton_self _
      refine ⟨hp, ?_⟩
      rw [← (sphereMul_zero_dirStep a a hp hp).1, hs, selfZonalLower, zero_smul, add_zero]
    | succ j ih =>
      obtain ⟨hq, hd⟩ := wh_next ha j ih.1 (hn j) (hn (j + 1)) ih.2
      refine ⟨hq, ?_⟩
      have hmul := hs (j + 1)
      rw [(sphereMul_eq_dirStep_add (l := j) a hq).1, hd, selfZonalLower,
        Nat.add_sub_cancel] at hmul
      exact add_right_cancel hmul
  exact ⟨P, he, hn, h₀, hs, fun j => (h j).1, fun j => (h j).2, fun j =>
    (wh_next ha j (h j).1 (hn j) (hn (j + 1)) (h j).2).2⟩

end HarmonicMap
