module

public import HarmonicMap.Defs.SelfMomentAction
public import HarmonicMap.SixSphere.SelfMomentPairSeries
import HarmonicMap.Sphere.LadderPolar

/-!
# Multiplier decomposition for the adjacent-degree estimate

III.3E.5, `main.tex` lines 13373–13394. Keep the skew operator
and its 8t scalar term together. The remaining scalar multiplier
in the lifted d direction can use the coordinate recurrence.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The lift preserves the squared norm of the coefficient vector. -/
theorem self_moment_lift_norm (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (t : Fin 6 → ℝ) :
    ‖selfMomentLift e t‖ ^ 2 = ∑ i, t i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [selfMomentLift]
  simp only [inner_sum, real_inner_smul_right, self_moment_lift_inner, sq]

/-- Multiplication along a lifted vector in the source frame. -/
theorem self_moment_lift_mul (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (d : Fin 6 → ℝ) (φ : 𝓛) :
    sphereMul 6 (selfMomentLift e d) φ =
      ∑ i : Fin 6, d i • sphereMul 6 (e i.castSucc) φ := by
  let L : 𝔼 →ₗ[ℝ] 𝓛 :=
    { toFun := fun a => sphereMul 6 a φ
      map_add' := fun a b => sphereMul_add a b φ
      map_smul' := fun t a => sphereMul_smul t a φ }
  change L (selfMomentLift e d) = _
  rw [selfMomentLift, map_sum]
  exact sum_congr rfl fun i _ => L.map_smul _ _

private theorem moment_nine_action_skew (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (g : ℝ)
    (t : Fin 6 → ℝ) (U V : Fin 7 → 𝓛) :
    let p := ∑ i : Fin 6, t i • U i.castSucc
    let q := ∑ i : Fin 6, sphereMul 6 (e i.castSucc) (U i.castSucc)
    (∑ i : Fin 6, ⟪g • (sphereMul 6 (e i.castSucc) p - t i • q), V i.castSucc⟫) =
      ∑ i : Fin 6, g * (∑ j : Fin 6, t j *
        (⟪sphereMul 6 (e i.castSucc) (U j.castSucc), V i.castSucc⟫ -
         ⟪sphereMul 6 (e i.castSucc) (U i.castSucc), V j.castSucc⟫)) := by
  intro p q
  simp only [p, q, map_sum, map_smul, real_inner_smul_left, inner_sub_left, sum_inner,
    mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  rw [sum_comm]

/-- Splitting off the scalar part of an opposite-parity multiplier. -/
theorem self_moment_nine_action (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (g a : ℝ)
    (t d : Fin 6 → ℝ) (U V : Fin 7 → 𝓛) :
    selfMomentPair e g a t d U V =
      (∑ r, ⟪selfMomentAction e g t U r, V r⟫) +
        a * (∑ r, ⟪sphereMul 6 (selfMomentLift e d) (U r), V r⟫) := by
  let A := fun r => ∑ i : Fin 6, (8 * t i) • sphereMul 6 (e i.castSucc) (U r)
  let p := ∑ i : Fin 6, t i • U i.castSucc
  let q := ∑ i : Fin 6, sphereMul 6 (e i.castSucc) (U i.castSucc)
  have h : (∑ r, ⟪selfMomentAction e g t U r, V r⟫) =
      (∑ i : Fin 6, ⟪g • (sphereMul 6 (e i.castSucc) p - t i • q), V i.castSucc⟫) +
        ∑ r, ⟪A r, V r⟫ := by
    simp only [Fin.sum_univ_castSucc (n := 6), selfMomentAction, Fin.lastCases_castSucc,
      Fin.lastCases_last, inner_add_left, sum_add_distrib, add_assoc, A, p, q]
  have h₁ : (∑ r, ⟪A r, V r⟫) =
      ∑ i : Fin 6, (8 * t i) * ∑ r, ⟪sphereMul 6 (e i.castSucc) (U r), V r⟫ := by
    simp only [A, sum_inner, real_inner_smul_left, mul_sum]
    rw [sum_comm]
  have h₂ : (∑ r, ⟪sphereMul 6 (selfMomentLift e d) (U r), V r⟫) =
      ∑ i : Fin 6, d i * ∑ r, ⟪sphereMul 6 (e i.castSucc) (U r), V r⟫ := by
    simp only [self_moment_lift_mul, sum_inner, real_inner_smul_left, mul_sum]
    rw [sum_comm]
  rw [h, h₁, h₂, add_assoc]
  unfold p q
  rw [moment_nine_action_skew e g t U V]
  simp only [selfMomentPair, add_mul, sum_add_distrib, mul_assoc, mul_sum]

end HarmonicMap
