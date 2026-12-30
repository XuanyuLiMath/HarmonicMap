module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The NV products at degree 7

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The NY projections paired with the V triples at degree 7. -/
theorem self_nq_seven_nv {r s u v : 𝓡}
    (hr : selfNFWithin r 15.9 15.912 102.889 102.939 445.11 445.39)
    (hs : selfNFWithin s 11.223 11.235 70.022 70.072 339.8 340.08)
    (hu : selfNFWithin u (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv : selfNFWithin v 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    (Real.sqrt 30)⁻¹ * selfNJDot r u ∈ Icc (-1.9608) 2.8685 ∧
    (Real.sqrt 30)⁻¹ * selfNJDot r v ∈ Icc 0.9739 10.7646 ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s u ∈ Icc (-1.2255) 2.2547 ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s v ∈ Icc 0.6268 7.4827 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_skew_scale
      (-17.0258402) (-9.0629998) (-6.1763401) 2.0587801 12.4630799 22.7148901
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_skew_scale
      27.3479999 50.9184002 (-11.3232901) 13.3820701 (-10.6893601) (-5.3413199)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_skew_scale
      (-12.0214501) (-6.3971099) (-4.2043201) 1.4014401 9.5143999 17.3440801
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_skew_scale
      19.3035599 35.9520001 (-7.7079201) 9.1093601 (-8.1619201) (-4.0775999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
