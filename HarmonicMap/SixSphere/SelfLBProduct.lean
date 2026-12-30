module

public import HarmonicMap.Defs.SelfLB
public import HarmonicMap.SixSphere.SelfLAProductSplit
public import HarmonicMap.SixSphere.SelfModeOrthogonality
import Mathlib.Tactic.Ring

/-!
# Resolving a normalized product against the quadratic mode

III.6A.5 of `main.tex`. The three projections sum to the angular
product for every choice of the matrix and direction.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- A scalar pairing with a homogeneous test only sees the contraction of its degree. -/
theorem self_lb_contract {j : ℕ} {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 j) (y : 𝓑) :
    ⟪φ, selfModeContract y⟫ = ⟪φ, ∑ k, degreeStep 5 j k (y k)⟫ := by
  have h := Submodule.inner_starProjection_left_eq_right (sphericalHarmonic 5 j)
    φ (selfModeContract y)
  rw [Submodule.starProjection_eq_self_iff.mpr hφ, selfModeContract, map_sum] at h
  exact h

/-- Testing the degree-two product of the linear field against a degree-two field. -/
theorem self_lb_product (M : 𝕄) (a : 𝔽) {y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    selfModeProduct a (selfLBField M) y = selfLBA M a y + selfLBB M a y + selfLBL M a y := by
  have he : selfModeProduct a (selfLBField M) y = ∑ k, ⟪selfLAProduct M a k, y k⟫ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := Submodule.inner_starProjection_left_eq_right (sphericalHarmonic 5 2)
      (sphereMul 5 a (selfLBField M k)) (y k)
    rw [Submodule.starProjection_eq_self_iff.mpr (hy k)] at h
    rw [← h, selfLBField, map_smul, map_smul]
    rfl
  obtain ⟨ha, hl, -⟩ := self_la_tangent_split M a
  rw [he, selfLBA, selfLBB, selfLBL, selfLATangent]
  simp only [Pi.sub_apply, Pi.add_apply, inner_sub_left, inner_add_left,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [self_mode_embed_pair hy, self_mode_embed_pair hy, self_lb_contract ha,
    self_lb_contract hl, selfLBUpper, selfLBLower, real_inner_smul_right, real_inner_smul_right]
  ring

end HarmonicMap
