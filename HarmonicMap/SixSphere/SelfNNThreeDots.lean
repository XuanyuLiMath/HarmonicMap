module

public import HarmonicMap.SixSphere.SelfNNDot
import Mathlib.Tactic.NormNum

/-!
# The eight trace products at degree 3

III.7B.6 of `main.tex`. Enclose each dot product before forming
the mixed coefficients.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- (EV13) against the scalar and matrix parts of both lowering inputs at degree 3. -/
theorem self_nn_three_dots {r s u₁ u₂ v₁ v₂ : 𝓡}
    (hr : selfNFWithin r 107.41 107.81 101.8 102.2 31.29 31.69)
    (hs : selfNFWithin s 55 55.4 45.35 45.75 (-13.22) (-12.82))
    (hu₁ : selfNFWithin u₁ 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hu₂ : selfNFWithin u₂ (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0)
    (hv₁ : selfNFWithin v₁ (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv₂ : selfNFWithin v₂ 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    selfNNProduct r u₁ ∈ Icc (-4.1715) (-0.6127) ∧
    selfNNProduct s u₁ ∈ Icc (-2.1056) (-0.4104) ∧
    selfNNProduct r u₂ ∈ Icc (-8.7003) (-4.1746) ∧
    selfNNProduct s u₂ ∈ Icc (-4.4444) (-2.1513) ∧
    selfNNProduct r v₁ ∈ Icc (-44.9498) (-21.4525) ∧
    selfNNProduct s v₁ ∈ Icc (-23.366) (-11.4761) ∧
    selfNNProduct r v₂ ∈ Icc 64.3772 133.3826 ∧
    selfNNProduct s v₂ ∈ Icc 33.437 68.4033 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu₁ self_nn_scale
      1.3963298 5.3905001 (-13.1838002) (-8.1439999) 0.5945099 1.1091501
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu₁ self_nn_scale
      0.7149999 2.7700001 (-5.9017501) (-3.6279999) (-0.4627002) (-0.2435799)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hu₂ self_nn_scale
      (-22.3166701) (-11.8150999) (-1.0220001) 0.6132002 (-0.0063382) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu₂ self_nn_scale
      (-11.4678001) (-6.0499999) (-0.4575001) 0.2745001 (-0.0000001) 0.0026441
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv₁ self_nn_scale
      (-115.3567001) (-61.2236998) (-6.1320001) 2.0440001 0.8761199 1.6161901
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv₁ self_nn_scale
      (-59.2780001) (-31.3499999) (-2.7450001) 0.9150001 (-0.6742201) (-0.3589599)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv₂ self_nn_scale
      184.7451998 344.9920001 (-11.2420002) 13.2860002 (-0.7605601) (-0.3754799)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv₂ self_nn_scale
      94.5999999 177.2800001 (-5.0325001) 5.9475001 0.1538399 0.3172801
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
