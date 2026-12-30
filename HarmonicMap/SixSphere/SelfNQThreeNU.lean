module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The NU products at degree 3

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The NY projections paired with the U triples at degree 3. -/
theorem self_nq_three_nu {r s u v : 𝓡}
    (hr : selfNFWithin r 204.34 204.74 443.19 443.59 (-216.39) (-215.99))
    (hs : selfNFWithin s 136.51 136.91 (-617.11) (-616.71) 95.82 96.22)
    (hu : selfNFWithin u 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hv : selfNFWithin v (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0) :
    (Real.sqrt 30)⁻¹ * selfNJDot r u ∈ Icc (-11.3454) (-5.3533) ∧
    (Real.sqrt 30)⁻¹ * selfNJDot r v ∈ Icc (-8.5477) (-3.6098) ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s u ∈ Icc 9.6639 16.399 ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s v ∈ Icc (-5.8539) (-1.6147) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_skew_scale
      2.6564198 10.2370002 (-57.2231101) (-35.4551999) (-7.5736501) (-4.1038099)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_skew_scale
      (-42.3811801) (-22.4773999) (-4.4359001) 2.6615401 (-0.0000001) 0.0432781
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_skew_scale
      1.7746298 6.8455001 49.3367999 79.6071901 1.8205799 3.3677001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_skew_scale
      (-28.3403701) (-15.0160999) (-3.7026601) 6.1711001 (-0.0192441) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
