module

public import HarmonicMap.SixSphere.SelfLBProduct
import HarmonicMap.SixSphere.SelfModeAxis
import HarmonicMap.SixSphere.SelfModeSelection
import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Trace contribution to the quadratic source

III.6A.5 of `main.tex`, (6A.3). The position field contracts to one, so the
trace couples only to the linear coordinate of the angular quadratic.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem lb_trace_factor (t : ℝ) :
    t = Real.sqrt 5 / 6 * (Real.sqrt 6 * ((selfModeV 2)⁻¹ * t)) := by
  have hv : selfModeV 2 = Real.sqrt 5 / Real.sqrt 6 := by
    unfold selfModeV
    rw [← Real.sqrt_div (by norm_num)]
    norm_num
  rw [hv]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- The trace term in the linear source on the lowering coordinate. -/
theorem self_lb_trace (J d e : 𝔽) {x y : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => (η : 𝔽) k)
    (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    selfModeInteraction J d e x y = Real.sqrt 5 / 6 * selfLBY (J + e) y := by
  have h : MemLp (fun _ : 𝕋 => (1 : ℝ)) 2 σ := memLp_const _
  let w := h.toLp _
  have hw : w ∈ sphericalHarmonic 5 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hX (k : Fin 6) : x k = sphereMul 5 (EuclideanSpace.single k 1) w := by
    apply Lp.ext
    filter_upwards [hx k, coeFn_sphereMul 5 (EuclideanSpace.single k 1) w,
      h.coeFn_toLp] with η hk hm hη
    change w η = 1 at hη
    rw [hk, hm, hη, EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_one]
  have hC : selfModeContract x = w := by
    simp only [selfModeContract, hX, sum_sphereMul_sphereMul]
  have hd := self_mode_selection d (by decide : 0 ≠ 2) (hC.symm ▸ hw :
    selfModeContract x ∈ sphericalHarmonic 5 0) hy
  have he : selfModeAxis e x = sphereMul 5 e w := by
    rw [← self_mode_contract_axial]
    simp only [selfModeAxis, hX, selfModeContract, selfModeAxial, map_smul]
  have hp : selfModeProduct J x y = ⟪sphereMul 5 J w, selfModeContract y⟫ := by
    rw [selfModeProduct, selfModeContract, inner_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hX, sphereMul_comm, sphereMul_symm]
  have hl : sphereMul 5 (J + e) w = selfLALinear (J + e) := by
    have hL : ⇑(selfLALinear (J + e)) =ᵐ[σ] fun η => ⟪(η : 𝔽), J + e⟫ :=
      (self_wh_six_lift _).2.1
    apply Lp.ext
    filter_upwards [coeFn_sphereMul 5 (J + e) w, h.coeFn_toLp, hL] with η hm hη h₁
    change w η = 1 at hη
    rw [hm, hη, mul_one, h₁]
  have h₁ : selfLALinear (J + e) ∈ sphericalHarmonic 5 1 := (self_wh_six_lift _).1
  rw [selfModeInteraction, hd, add_zero, hp, he, real_inner_comm _ (selfModeContract y),
    ← inner_add_left, ← sphereMul_add, hl, self_lb_contract h₁, selfLBY, selfLBLower,
    real_inner_smul_left, real_inner_smul_right]
  exact lb_trace_factor _

end HarmonicMap
