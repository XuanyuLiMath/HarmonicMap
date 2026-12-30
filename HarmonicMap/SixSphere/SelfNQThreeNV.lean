module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The NV products at degree 3

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The NY projections paired with the V triples at degree 3. -/
theorem self_nq_three_nv {r s u v : 𝓡}
    (hr : selfNFWithin r 204.34 204.74 443.19 443.59 (-216.39) (-215.99))
    (hs : selfNFWithin s 136.51 136.91 (-617.11) (-616.71) 95.82 96.22)
    (hu : selfNFWithin u (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv : selfNFWithin v 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    (Real.sqrt 30)⁻¹ * selfNJDot r u ∈ Icc (-46.8712) (-20.7494) ∧
    (Real.sqrt 30)⁻¹ * selfNJDot r v ∈ Icc 55.7328 131.0935 ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s u ∈ Icc (-28.5096) (-6.55) ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s v ∈ Icc 27.7993 92.1717 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_skew_scale
      (-219.0718002) (-116.4737999) (-26.6154001) 8.8718001 (-11.0358901) (-6.0477199)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_skew_scale
      351.4647999 655.1680002 (-48.7949001) 57.6667001 2.5918799 5.1933601
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_skew_scale
      (-146.4937002) (-77.8106998) (-12.3422001) 37.0266001 2.6829599 4.9072201
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_skew_scale
      234.7971998 438.1120001 (-80.2243001) 67.8821002 (-2.3092802) (-1.1498399)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
