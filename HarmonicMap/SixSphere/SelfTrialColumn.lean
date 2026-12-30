module

public import HarmonicMap.Link.Array
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The scaled weak column

III.2A.3–4, `main.tex` lines 10604–10629 and 10772–10816. Expand the
Jacobi form of the combination of a rotation column, a projection
column and an axial derivative. The coefficients remain free.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

private theorem trial_scale {u V W : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hV : IsLinkVariation u V) (hW : IsLinkVariation u W) (h m : ℝ) :
    shiftedJacobiForm h u (fun ξ => m • V ξ) = m ^ 2 * shiftedJacobiForm h u V ∧
    shiftedJacobiBilin h u (fun ξ => m • V ξ) W = m * shiftedJacobiBilin h u V W := by
  have he : (fun ξ => m • V ξ) = fun ξ => V ξ + (m - 1) • V ξ := by
    funext ξ
    module
  rw [he, shiftedJacobiForm_add_smul (d := 6) (k := 6) h _ hu.contDiffOn hV.1 hV.1,
    shiftedJacobiBilin_self,
    shiftedJacobiBilin_add_smul_left (d := 6) (k := 6) h _ hu.contDiffOn hV.1 hV.1 hW.1]
  constructor <;> ring

/-- Admissibility and all six terms of the scaled column form. -/
theorem self_trial_column {u V P F : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hV : IsLinkVariation u V) (hP : IsLinkVariation u P) (hF : IsLinkVariation u F)
    (h m n q : ℝ) :
    let W := fun ξ => m • V ξ + n • P ξ + q • F ξ
    let H := shiftedJacobiForm h u
    let B := shiftedJacobiBilin h u
    IsLinkVariation u W ∧ H W = m ^ 2 * H V + n ^ 2 * H P + q ^ 2 * H F +
      2 * m * n * B V P + 2 * q * (m * B V F + n * B P F) := by
  intro W H B
  have hm : ContDiffOn ℝ ∞ (homExt fun ξ => m • V ξ) {0}ᶜ := hV.1.const_smul m
  have hn : ContDiffOn ℝ ∞ (homExt fun ξ => m • V ξ + n • P ξ) {0}ᶜ :=
    hm.add (hP.1.const_smul n)
  refine ⟨⟨hn.add (hF.1.const_smul q), fun ξ hξ => ?_⟩, ?_⟩
  · simp [W, inner_add_right, real_inner_smul_right, hV.2 ξ hξ, hP.2 ξ hξ, hF.2 ξ hξ]
  · unfold W H B
    rw [shiftedJacobiForm_add_smul h q hu.contDiffOn hF.1 hn,
      shiftedJacobiForm_add_smul h n hu.contDiffOn hP.1 hm,
      shiftedJacobiBilin_comm h u F, shiftedJacobiBilin_comm h u P,
      shiftedJacobiBilin_add_smul_left h n hu.contDiffOn hm hP.1 hF.1,
      (trial_scale hu hV hP h m).1, (trial_scale hu hV hP h m).2,
      (trial_scale hu hV hF h m).2]
    ring

end HarmonicMap
