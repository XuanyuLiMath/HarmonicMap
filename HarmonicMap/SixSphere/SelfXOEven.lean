module

public import HarmonicMap.SixSphere.SelfWRParity
import HarmonicMap.SixSphere.SelfWRLow
import Mathlib.Tactic.Ring

/-!
# Even residual mass in the interaction of averages

III.4D.3, `main.tex` lines 15014–15027, (4D.2). Removing the constant
and centered quadratic from the even profile leaves exactly the
even coefficients of the original profile starting in degree four.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Parseval for the even part after subtracting its first two zonal modes. -/
theorem self_xo_even (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let f := fun t => (F t + F (-t)) / 2
    let m := ∫ t, f t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν)
    let P := fun t : ℝ => m + 21 / 8 * (t ^ 2 - 1 / 7) * b
    HasSum (fun i => selfZonalCoeff ν F (2 * i + 4) ^ 2) (∫ t, (f t - P t) ^ 2 ∂ν) := by
  intro ν f m b P
  have cr : ContinuousOn (fun t => F (-t)) (Icc (-1) 1) :=
    hf.comp continuousOn_id.neg fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cf : ContinuousOn f (Icc (-1) 1) := (hf.add cr).div_const 2
  have ef (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : f (-t) = f t := by
    unfold f
    rw [neg_neg, add_comm]
  have hs : HasSum (fun i => selfZonalCoeff ν f (2 * i) ^ 2) (∫ t, f t ^ 2 ∂ν) :=
    self_wr_even_mass a ha cf ef
  have ht := (hasSum_nat_add_iff' 2).mpr hs
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.mul_zero, Nat.mul_one] at ht
  have hp : (∫ t, (f t - P t) ^ 2 ∂ν) =
      (∫ t, f t ^ 2 ∂ν) - (selfZonalCoeff ν f 0 ^ 2 + selfZonalCoeff ν f 2 ^ 2) :=
    (self_wr_low a ha cf).2.2.2
  rw [hp]
  refine ht.congr_fun fun i => ?_
  rw [show 2 * (i + 2) = 2 * i + 4 by omega]
  let g := fun t => 1 * F t + (-1) * f t
  have og (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : g (-t) = -g t := by
    unfold g f
    rw [neg_neg]
    ring
  have hz : selfZonalCoeff ν g (2 * i + 4) = 0 :=
    (self_zonal_odd a ha og _ ⟨i + 2, by omega⟩).1
  have hl : selfZonalCoeff ν g (2 * i + 4) =
      1 * selfZonalCoeff ν F (2 * i + 4) + (-1) * selfZonalCoeff ν f (2 * i + 4) :=
    self_zonal_linear a ha hf cf 1 (-1) _
  rw [hl, one_mul, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at hz
  rw [hz]

end HarmonicMap
