module

public import HarmonicMap.SixSphere.SelfNNDot
import Mathlib.Tactic.NormNum

/-!
# The eight trace products at degree 7

III.7B.6 of `main.tex`. Enclose each dot product before forming
the mixed coefficients.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- (EV13) against the scalar and matrix parts of both lowering inputs at degree 7. -/
theorem self_nn_seven_dots {r s u₁ u₂ v₁ v₂ : 𝓡}
    (hr : selfNFWithin r 6.046 6.058 35.339 35.389 191.82 192.1)
    (hs : selfNFWithin s 3.288 3.3 19.508 19.558 109.81 110.09)
    (hu₁ : selfNFWithin u₁ 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hu₂ : selfNFWithin u₂ (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0)
    (hv₁ : selfNFWithin v₁ (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv₂ : selfNFWithin v₂ 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    selfNNProduct r u₁ ∈ Icc (-0.3139) 1.5651 ∧
    selfNNProduct s u₁ ∈ Icc (-0.1469) 0.916 ∧
    selfNNProduct r u₂ ∈ Icc (-0.6137) (-0.1686) ∧
    selfNNProduct s u₂ ∈ Icc (-0.3358) (-0.0909) ∧
    selfNNProduct r v₁ ∈ Icc (-1.2056) 2.6308 ∧
    selfNNProduct s v₁ ∈ Icc (-0.6075) 1.5399 ∧
    selfNNProduct r v₂ ∈ Icc 0.7064 8.0814 ∧
    selfNNProduct s v₂ ∈ Icc 0.321 4.3921 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu₁ self_nn_scale
      0.0785979 0.3029001 (-4.5651812) (-2.8271199) 3.6445799 6.7235001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu₁ self_nn_scale
      0.0427439 0.1650001 (-2.5229821) (-1.5606399) 2.0863899 3.8531501
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hu₂ self_nn_scale
      (-1.2540061) (-0.6650599) (-0.3538902) 0.2123341 (-0.0384201) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu₂ self_nn_scale
      (-0.6831001) (-0.3616799) (-0.1955801) 0.1173481 (-0.0220182) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv₁ self_nn_scale
      (-6.4820602) (-3.4462199) (-2.1233402) 0.7077802 5.3709599 9.7971001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv₁ self_nn_scale
      (-3.5310001) (-1.8741599) (-1.1734801) 0.3911601 3.0746799 5.6145901
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv₂ self_nn_scale
      10.3991199 19.3856001 (-3.8927901) 4.6005701 (-4.6104001) (-2.3018399)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv₂ self_nn_scale
      5.6553599 10.5600001 (-2.1513801) 2.5425402 (-2.6421601) (-1.3177199)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
