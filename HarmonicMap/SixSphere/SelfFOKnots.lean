module

public import HarmonicMap.SixSphere.SelfFOPivot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Checking the odd average at the knots

III.5D.4 of `main.tex`. Use the lower bounds of the pivot table. At
0.20 the fourth test uses the upper bound 2.273 on Q.
-/

public section

namespace HarmonicMap

/-- Both endpoints of the squared spread at g = 0. -/
theorem self_fo_knot_0 (F : ℕ → ℝ) (hf : F 1 = 0) :
    0 ≤ selfFOForm 0 0 1.2 F ∧ 0 ≤ selfFOForm 1 0 1.2 F := by
  constructor
  · apply self_fo_certificate 0 0 1.2 F hf 4.27 4.23 2.29 (-0.2)
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]
  · apply self_fo_certificate 1 0 1.2 F hf 18.5 18.5 11.5 3.6
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]

/-- Both endpoints of the squared spread at g = 0.08. -/
theorem self_fo_knot_1 (F : ℕ → ℝ) (hf : F 1 = 0) :
    0 ≤ selfFOForm 0 0.08 4.87 F ∧ 0 ≤ selfFOForm 1 0.08 4.87 F := by
  constructor
  · apply self_fo_certificate 0 0.08 4.87 F hf 17.8 17.4 10.35 2.5
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]
  · apply self_fo_certificate 1 0.08 4.87 F hf 29.8 27.7 16.2 4.7
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]

/-- Both endpoints of the squared spread at g = 0.125. -/
theorem self_fo_knot_2 (F : ℕ → ℝ) (hf : F 1 = 0) :
    0 ≤ selfFOForm 0 0.125 6.35 F ∧ 0 ≤ selfFOForm 1 0.125 6.35 F := by
  constructor
  · apply self_fo_certificate 0 0.125 6.35 F hf 24.7 23.3 13.65 3.5
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]
  · apply self_fo_certificate 1 0.125 6.35 F hf 35.6 32.1 18.3 5.4
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]

/-- Both endpoints of the squared spread at g = 0.20. -/
theorem self_fo_knot_3 (F : ℕ → ℝ) (hf : F 1 = 0) :
    0 ≤ selfFOForm 0 0.20 8.473 F ∧ 0 ≤ selfFOForm 1 0.20 8.473 F := by
  constructor
  · apply self_fo_certificate 0 0.20 8.473 F hf 35 31.4 17.9 4.8
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]
  · apply self_fo_certificate 1 0.20 8.473 F hf 44.4 38.1 21.3 6.2
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]

/-- Both endpoints of the squared spread at g = 0.40. -/
theorem self_fo_knot_4 (F : ℕ → ℝ) (hf : F 1 = 0) :
    0 ≤ selfFOForm 0 0.40 12.8 F ∧ 0 ≤ selfFOForm 1 0.40 12.8 F := by
  constructor
  · apply self_fo_certificate 0 0.40 12.8 F hf 56.8 46 25.14 7.1
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]
  · apply self_fo_certificate 1 0.40 12.8 F hf 63.3 49.8 26.9 7.9
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]

/-- Both endpoints of the squared spread at g = 0.60. -/
theorem self_fo_knot_5 (F : ℕ → ℝ) (hf : F 1 = 0) :
    0 ≤ selfFOForm 0 0.60 16.6 F ∧ 0 ≤ selfFOForm 1 0.60 16.6 F := by
  constructor
  · apply self_fo_certificate 0 0.60 16.6 F hf 72.5 55.15 29.5 8.5
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]
  · apply self_fo_certificate 1 0.60 16.6 F hf 77.1 57.5 30.5 9.1
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]

/-- Both endpoints of the squared spread at g = 1. -/
theorem self_fo_knot_6 (F : ℕ → ℝ) (hf : F 1 = 0) :
    0 ≤ selfFOForm 0 1 23.4 F ∧ 0 ≤ selfFOForm 1 1 23.4 F := by
  constructor
  · apply self_fo_certificate 0 1 23.4 F hf 93.6 66.18 34.96 10.4
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]
  · apply self_fo_certificate 1 1 23.4 F hf 96.1 67.2 35.3 10.8
    norm_num [selfFOA, selfFOC, selfFOWeight, self_zonal_a_sq, self_zonal_d_sq]

end HarmonicMap
