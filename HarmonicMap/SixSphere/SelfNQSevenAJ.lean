module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The AJ products at degree 7

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RA projections paired with the J triples at degree 7. -/
theorem self_nq_seven_aj {r s u v : 𝓡}
    (hr : selfNFWithin r 1.1 1.112 1.102 1.152 64.05 64.33)
    (hs : selfNFWithin s (-0.598) (-0.586) (-5.023) (-4.973) (-11.71) (-11.43))
    (hu : selfNFWithin u 1.82 3.3 (-1.14) (-0.58) 0.124 0.221)
    (hv : selfNFWithin v (-3.43) (-2.02) (-0.43) (-0.096) 0.042 0.081) :
    selfNJDot r u ∈ Icc 8.6308 17.2475 ∧
    selfNJDot r v ∈ Icc (-1.6196) 2.8831 ∧
    selfNJDot s u ∈ Icc (-1.6771) 3.2425 ∧
    selfNJDot s v ∈ Icc 0.7125 3.7311 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nq_dot hr hu
      2.0019999 3.6696001 (-1.3132801) (-0.6391599) 7.9421999 14.2169301
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hr hv
      (-3.8141602) (-2.2219999) (-0.4953601) (-0.1057919) 2.6900999 5.2107301
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hu
      (-1.9734001) (-1.0665199) 2.8843399 5.7262201 (-2.5879102) (-1.4173199)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hv
      1.1837198 2.0511401 0.4774079 2.1598901 (-0.9485101) (-0.4800599)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
