module

public import HarmonicMap.SixSphere.SelfNNDot
import Mathlib.Tactic.NormNum

/-!
# The eight trace products at degree 5

III.7B.6 of `main.tex`. Enclose each dot product before forming
the mixed coefficients.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- (EV13) against the scalar and matrix parts of both lowering inputs at degree 5. -/
theorem self_nn_five_dots {r s u₁ u₂ v₁ v₂ : 𝓡}
    (hr : selfNFWithin r 13.84 14.24 163.72 164.12 105.86 106.26)
    (hs : selfNFWithin s 7.63 8.03 89.78 90.18 39.7 40.1)
    (hu₁ : selfNFWithin u₁ 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hu₂ : selfNFWithin u₂ (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0)
    (hv₁ : selfNFWithin v₁ (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv₂ : selfNFWithin v₂ 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    selfNNProduct r u₁ ∈ Icc (-7.0737) (-3.2297) ∧
    selfNNProduct s u₁ ∈ Icc (-4.0175) (-2.0039) ∧
    selfNNProduct r u₂ ∈ Icc (-1.7182) (-0.2002) ∧
    selfNNProduct s u₂ ∈ Icc (-0.9587) (-0.111) ∧
    selfNNProduct r v₁ ∈ Icc (-8.2438) 0.3031 ∧
    selfNNProduct s v₁ ∈ Icc (-4.8045) (-0.1863) ∧
    selfNNProduct r v₂ ∈ Icc 1.1929 24.4602 ∧
    selfNNProduct s v₂ ∈ Icc 0.8352 13.768 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu₁ self_nn_scale
      0.1799199 0.7120002 (-21.1714802) (-13.0975999) 2.0113399 3.7191002
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu₁ self_nn_scale
      0.0991899 0.4015001 (-11.6332202) (-7.1823999) 0.7542999 1.4035002
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hu₂ self_nn_scale
      (-2.9476801) (-1.5223999) (-1.6412001) 0.9847201 (-0.0212522) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu₂ self_nn_scale
      (-1.6622101) (-0.8392999) (-0.9018001) 0.5410801 (-0.0080202) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv₁ self_nn_scale
      (-15.2368001) (-7.8887998) (-9.8472001) 3.2824001 2.9640799 5.4192601
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv₁ self_nn_scale
      (-8.5921001) (-4.3490999) (-5.4108001) 1.8036001 1.1115999 2.0451001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv₂ self_nn_scale
      23.8047999 45.5680002 (-18.0532001) 21.3356002 (-2.5502401) (-1.2703199)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv₂ self_nn_scale
      13.1235999 25.6960001 (-9.9198001) 11.7234002 (-0.9624001) (-0.4763999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
