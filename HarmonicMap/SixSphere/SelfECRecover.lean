module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.SixSphere.SelfAKLowerRecover
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.SixSphere.SelfAKSplitCost
import HarmonicMap.SixSphere.SelfAWTwoAxis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The weighted mass of the even cubic

III.5G.1 of `main.tex`. In (EC1) and (5G.2) the normalized lowering
contraction recovers exactly the part of the cubic charged at rate 150.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ec_cubic_mass (F : 𝔽 → 𝔽) :
    let B := fun k => harmonicProj 5 3 (fun η : 𝕋 => F η k)
    (∫ η : 𝕋, ‖degreePart 5 3 F η‖ ^ 2 ∂σ) = ∑ k, ‖B k‖ ^ 2 := by
  intro B
  simp_rw [EuclideanSpace.real_norm_sq_eq (degreePart 5 3 F _)]
  change (∫ η : 𝕋, ∑ k, B k η ^ 2 ∂σ) = _
  rw [integral_finsetSum _ fun k _ => (Lp.memLp (B k)).integrable_sq]
  refine sum_congr rfl fun k _ => ?_
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl
    Filter.EventuallyEq.rfl]
  simp only [sq]

/-- Recover the two weights of the cubic square from the angular contraction. -/
theorem self_ec_recover (F : 𝔽 → 𝔽) (hF : Continuous (fun η : 𝕋 => F η))
    (Y : 𝕄) (hy : Yᵀ = Y) (ht : Y.trace = 0)
    (hp : ∀ W : 𝕄, Wᵀ = W → W.trace = 0 →
      (∫ η : 𝕋, ⟪degreePart 5 3 F η - selfAKLower Y η, selfAKLower W η⟫ ∂σ) = 0) :
    let B := fun k => harmonicProj 5 3 (fun η : 𝕋 => F η k)
    let N := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (B k))
    100 * ((∑ k, ‖B k‖ ^ 2) + 0.5 * ‖N‖ ^ 2) =
      150 * (∫ η : 𝕋, ‖selfAKLower Y η‖ ^ 2 ∂σ) +
      100 * (∫ η : 𝕋, ‖degreePart 5 3 F η - selfAKLower Y η‖ ^ 2 ∂σ) := by
  intro B N
  have hv : selfModeV 3 = Real.sqrt 3 / 2 := by
    rw [show selfModeV 3 = Real.sqrt (3 / 2 ^ 2) by norm_num [selfModeV],
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hn : ‖N‖ = ‖Y‖ := by
    unfold N B
    rw [hv, self_ak_lower_recover F hF Y hy ht hp]
    exact (self_aw_two_isometry Y hy ht).1
  let L := fun η : 𝕋 => selfAKLower Y η
  let R := fun η : 𝕋 => degreePart 5 3 F η - L η
  have il : MemLp L 2 σ := self_ak_lower_mem Y
  have ir : MemLp R 2 σ := (self_ak_degree_mem F 3).sub il
  have he := self_ak_perp_sq R L ir il (hp Y hy ht)
  have hl : (∫ η, ‖L η‖ ^ 2 ∂σ) = ‖Y‖ ^ 2 := (self_axes_isometry Y hy ht).2
  simp only [R, sub_add_cancel] at he
  rw [ec_cubic_mass F, hl] at he
  change 100 * ((∑ k, ‖B k‖ ^ 2) + 0.5 * ‖N‖ ^ 2) =
    150 * (∫ η, ‖L η‖ ^ 2 ∂σ) + 100 * (∫ η, ‖R η‖ ^ 2 ∂σ)
  rw [hl, hn]
  change (∑ k, ‖B k‖ ^ 2) = (∫ η, ‖R η‖ ^ 2 ∂σ) + ‖Y‖ ^ 2 at he
  rw [he]
  ring

end HarmonicMap
