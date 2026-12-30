module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The RU products at degree 5

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RY projections paired with the U triples at degree 5. -/
theorem self_nq_five_ru {r s u v : 𝓡}
    (hr : selfNFWithin r 53.69 54.09 478.55 478.95 752.71 753.11)
    (hs : selfNFWithin s 37.83 38.23 321.29 321.69 (-2033.77) (-2033.37))
    (hu : selfNFWithin u 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hv : selfNFWithin v (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0) :
    (Real.sqrt 120)⁻¹ * selfNJDot r u ∈ Icc (-4.271) (-0.8416) ∧
    (Real.sqrt 120)⁻¹ * selfNJDot r v ∈ Icc (-1.4732) (-0.2767) ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s u ∈ Icc (-10.2415) (-5.6985) ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s v ∈ Icc (-1.0162) (-0.1664) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_sym_scale
      0.6979699 2.7045002 (-61.7845501) (-38.2839999) 14.3014899 26.3588502
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_sym_scale
      (-11.1966302) (-5.9058999) (-4.7895001) 2.8737001 (-0.1506221) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_sym_scale
      0.4917898 1.9115001 (-41.4980101) (-25.7031999) (-71.1819501) (-38.6340298)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_sym_scale
      (-7.9136101) (-4.1612999) (-3.2169001) 1.9301401 (-0.0000001) 0.4067541
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
