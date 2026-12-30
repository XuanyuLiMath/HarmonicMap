module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The NU products at degree 7

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The NY projections paired with the U triples at degree 7. -/
theorem self_nq_seven_nu {r s u v : 𝓡}
    (hr : selfNFWithin r 15.9 15.912 102.889 102.939 445.11 445.39)
    (hs : selfNFWithin s 11.223 11.235 70.022 70.072 339.8 340.08)
    (hu : selfNFWithin u 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hv : selfNFWithin v (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0) :
    (Real.sqrt 30)⁻¹ * selfNJDot r u ∈ Icc (-0.8428) 1.4887 ∧
    (Real.sqrt 30)⁻¹ * selfNJDot r v ∈ Icc (-0.8057) (-0.2064) ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s u ∈ Icc (-0.4451) 1.2531 ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s v ∈ Icc (-0.5651) (-0.1485) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_skew_scale
      0.2066999 0.7956002 (-13.2791311) (-8.2311199) 8.4570899 15.5886501
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_skew_scale
      (-3.2937841) (-1.7489999) (-1.0293901) 0.6176341 (-0.0890781) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_skew_scale
      0.1458989 0.5617501 (-9.0392882) (-5.6017599) 6.4561999 11.9028002
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_skew_scale
      (-2.3256451) (-1.2345299) (-0.7007201) 0.4204321 (-0.0680162) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
