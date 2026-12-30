module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The RV products at degree 3

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RY projections paired with the V triples at degree 3. -/
theorem self_nq_three_rv {r s u v : 𝓡}
    (hr : selfNFWithin r 281.73 282.13 871.69 872.09 (-394.92) (-394.52))
    (hs : selfNFWithin s 163.36 163.76 (-2185.55) (-2185.15) 631.72 632.12)
    (hu : selfNFWithin u (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv : selfNFWithin v 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    (Real.sqrt 120)⁻¹ * selfNJDot r u ∈ Icc (-34.1731) (-14.0755) ∧
    (Real.sqrt 120)⁻¹ * selfNJDot r v ∈ Icc 35.9104 93.6302 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s u ∈ Icc (-18.3713) 6.4136 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s v ∈ Icc (-1.6719) 69.0919 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_sym_scale
      (-301.8791001) (-160.5860998) (-52.3254001) 17.4418001 (-20.1409201) (-11.0465599)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_sym_scale
      484.5755999 902.8160001 (-95.9299001) 113.3717001 4.7342399 9.4780801
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_sym_scale
      (-175.2232001) (-93.1151999) (-43.7110002) 131.1330001 17.6881599 32.2381201
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_sym_scale
      280.9791999 524.0320001 (-284.1215002) 240.4105001 (-15.1708801) (-7.5806399)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
