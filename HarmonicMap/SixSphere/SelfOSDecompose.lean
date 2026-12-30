module

public import HarmonicMap.SixSphere.SelfXOCauchy
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two projections of an odd symmetric entry

III.5F.4 of `main.tex`. The orthogonal remainder for the
first projection has a smaller correlation with the second
direction. The squared norm of the difference is 2/147.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- The remainder after projection off a unit vector and its mixed moment. -/
theorem self_os_decompose {ν : Measure ℝ} {e z f : ℝ → ℝ}
    (he : MemLp e 2 ν) (hz : MemLp z 2 ν) (hf : MemLp f 2 ν)
    (he₂ : (∫ t, e t ^ 2 ∂ν) = 1) (hez : (∫ t, e t * z t ∂ν) = 2 / 7)
    (hz₂ : (∫ t, z t ^ 2 ∂ν) = 2 / 21) :
    let b := ∫ t, e t * f t ∂ν
    let R := fun t => f t - b * e t
    let X := ∫ t, R t ^ 2 ∂ν
    let m := ∫ t, z t * R t ∂ν
    MemLp R 2 ν ∧ (∫ t, e t * R t ∂ν) = 0 ∧ (∫ t, f t ^ 2 ∂ν) = b ^ 2 + X ∧
      (∫ t, z t * f t ∂ν) = 2 / 7 * b + m ∧ m ^ 2 ≤ 2 / 147 * X := by
  intro b R X m
  have ir : MemLp R 2 ν := hf.sub (he.const_mul b)
  have ief : Integrable (fun t => e t * f t) ν := he.integrable_mul hf
  have ieR : Integrable (fun t => e t * R t) ν := he.integrable_mul ir
  have iez : Integrable (fun t => e t * z t) ν := he.integrable_mul hz
  have izR : Integrable (fun t => z t * R t) ν := hz.integrable_mul ir
  have h₀ : (∫ t, e t * R t ∂ν) = 0 := by
    have h (t) : e t * R t = e t * f t - b * e t ^ 2 := by unfold R; ring
    simp_rw [h]
    rw [integral_sub ief (he.integrable_sq.const_mul b),
      integral_const_mul, he₂, mul_one]
    exact sub_self _
  refine ⟨ir, h₀, ?_, ?_, ?_⟩
  · have h (t) : f t ^ 2 = b ^ 2 * e t ^ 2 + 2 * b * (e t * R t) + R t ^ 2 := by
      unfold R
      ring
    have i : Integrable (fun t => b ^ 2 * e t ^ 2 + 2 * b * (e t * R t)) ν :=
      (he.integrable_sq.const_mul _).add (ieR.const_mul _)
    simp_rw [h]
    rw [integral_add i ir.integrable_sq, integral_add (he.integrable_sq.const_mul _)
      (ieR.const_mul _), integral_const_mul, integral_const_mul, h₀, he₂]
    unfold X
    ring
  · have h (t) : z t * f t = b * (e t * z t) + z t * R t := by unfold R; ring
    simp_rw [h]
    rw [integral_add (iez.const_mul _) izR,
      integral_const_mul, hez, mul_comm b]
  · let Z := fun t => z t - 2 / 7 * e t
    have iz : MemLp Z 2 ν := hz.sub (he.const_mul _)
    have hz' : (∫ t, Z t ^ 2 ∂ν) = 2 / 147 := by
      have h (t) : Z t ^ 2 = z t ^ 2 - 4 / 7 * (e t * z t) + 4 / 49 * e t ^ 2 := by
        unfold Z
        ring
      have i : Integrable (fun t => z t ^ 2 - 4 / 7 * (e t * z t)) ν :=
        hz.integrable_sq.sub (iez.const_mul _)
      simp_rw [h]
      rw [integral_add i (he.integrable_sq.const_mul _), integral_sub hz.integrable_sq
        (iez.const_mul _), integral_const_mul, integral_const_mul, he₂, hez, hz₂]
      norm_num
    have hm : (∫ t, Z t * R t ∂ν) = m := by
      have h (t) : Z t * R t = z t * R t - 2 / 7 * (e t * R t) := by unfold Z; ring
      simp_rw [h]
      rw [integral_sub izR (ieR.const_mul _),
        integral_const_mul, h₀, mul_zero, sub_zero]
    have iZR : Integrable (fun t => Z t * R t) ν := iz.integrable_mul ir
    rw [← hm, ← hz']
    exact self_xo_cauchy iz.integrable_sq ir.integrable_sq iZR
      (Filter.Eventually.of_forall fun _ => ⟨sq_nonneg _, sq_nonneg _, (mul_pow _ _ _).le⟩)

end HarmonicMap
