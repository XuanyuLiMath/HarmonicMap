module

public import HarmonicMap.SixSphere.SelfAxisLower
public import HarmonicMap.SixSphere.SelfAxisUpper
public import HarmonicMap.SixSphere.SelfAxisPayment
import HarmonicMap.Link.ArrayCurrent

/-!
# The individual axis bound (AX2)

III.1.12. Combine both directional energy estimates before normalizing.
The two appearances of the lowering step from degree two cancel.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k} {x : Fin 7 → ℝ}
  {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}

private theorem axis_unscaled (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (i : Fin 7) :
    let S := ∑' j : ℕ, ((j : ℝ) + 2) * degreeMass u (j + 2)
    let B := ‖sphereAverage u‖ ^ 2
    firstHarmonicMass u * (x i - 1) ≤ 1.75 * (linkEnergy u - 6) + 12 * B
      - (3.5 * S - 4.5 * (1 - (B + firstHarmonicMass u))) := by
  have h₁ := self_axis_upper hu hharm hF i
  have h₂ := self_axis_payment hu (e.norm_eq_one i)
  have h₃ := self_axis_lower hu hharm (e.norm_eq_one i)
  have hl := hF.inner_firstHarmonic i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at hl
  dsimp only at h₁ h₂ h₃ ⊢
  rw [hl] at h₃
  linarith only [h₁, h₂, h₃, sq_nonneg ‖sphereAverage u‖,
    degreeMass_nonneg (fun ξ : 𝔼 6 => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ) 3]

private theorem axis_sum (hu : IsSmoothLink 6 k u) :
    let D := sixHarmonics u x
    let S := ∑' j : ℕ, ((j : ℝ) + 2) * degreeMass u (j + 2)
    HasSum (fun j : ℕ => (3.5 * ((j : ℝ) + 2) - 4.5) * D.q (j + 2))
      ((3.5 * S - 4.5 * (1 - (D.B + D.s))) / D.t) := by
  intro D S
  obtain ⟨h, -, h₀, h₁, -⟩ := degreeMass_sums hu
  have hn := (hasSum_nat_add_iff' 2).mpr h
  rw [Finset.sum_range_succ, Finset.sum_range_one, h₀, h₁] at hn
  have hj : Summable fun j : ℕ => (j : ℝ) * degreeMass u j := by
    simp only [degreeMass, Finset.mul_sum]
    exact summable_sum fun α _ => summable_mul_harmonicComponentSq (contDiffOn_homExt_coord hu α)
  have hS : HasSum (fun j : ℕ => ((j : ℝ) + 2) * degreeMass u (j + 2)) S := by
    apply Summable.hasSum
    simpa using (summable_nat_add_iff 2).mpr hj
  refine (((hS.mul_left 3.5).sub (hn.mul_left 4.5)).div_const D.t).congr_fun fun j => ?_
  have hq : D.q (j + 2) = degreeMass u (j + 2) / D.t := by
    change (if j + 2 = 1 then 0 else degreeMass u (j + 2) / D.t) = _
    rw [ite_eq_right (by omega)]
  rw [hq]
  ring

/-- The full axis bound (AX2) with the nonnegative higher-degree correction. -/
theorem self_axis_bound (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (i : Fin 7) :
    let D := sixHarmonics u x
    let J := ∑' j : ℕ, (3.5 * ((j : ℝ) + 2) - 4.5) * D.q (j + 2)
    0 ≤ J ∧ x i - 1 ≤ 1.75 * D.z + 12 * D.z * D.eStar - D.z * J := by
  intro D J
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  constructor
  · apply tsum_nonneg
    intro j
    have hq : 0 ≤ D.q (j + 2) := by
      change 0 ≤ if j + 2 = 1 then 0 else degreeMass u (j + 2) / D.t
      rw [ite_eq_right (by omega)]
      exact div_nonneg (degreeMass_nonneg u _) ht0.le
    exact mul_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) j]) hq
  · unfold J
    rw [(axis_sum (x := x) hu).tsum_eq]
    apply (mul_le_mul_iff_right₀ hs0).mp
    refine (axis_unscaled hu hharm hF i).trans_eq ?_
    let S := ∑' j : ℕ, ((j : ℝ) + 2) * degreeMass u (j + 2)
    change 1.75 * D.t + 12 * D.B - (3.5 * S - 4.5 * (1 - (D.B + D.s))) =
      D.s * (1.75 * (D.t / D.s) + 12 * (D.t / D.s) * (D.B / D.t)
        - D.t / D.s * ((3.5 * S - 4.5 * (1 - (D.B + D.s))) / D.t))
    field_simp

end HarmonicMap
