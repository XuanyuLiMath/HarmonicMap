module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The AJ products at degree 3

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RA projections paired with the J triples at degree 3. -/
theorem self_nq_three_aj {r s u v : 𝓡}
    (hr : selfNFWithin r 59.56 59.96 15.67 16.07 126.69 127.09)
    (hs : selfNFWithin s 9.17 9.57 (-69.9) (-69.5) 103.97 104.37)
    (hu : selfNFWithin u 1.82 3.3 (-1.14) (-0.58) 0.124 0.221)
    (hv : selfNFWithin v (-3.43) (-2.02) (-0.43) (-0.096) 0.042 0.081) :
    selfNJDot r u ∈ Icc 105.7888 216.8664 ∧
    selfNJDot r v ∈ Icc (-207.2521) (-111.5211) ∧
    selfNJDot s u ∈ Icc 69.8915 134.3329 ∧
    selfNJDot s v ∈ Icc (-21.7865) 19.9877 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nq_dot hr hu
      108.3991999 197.8680001 (-18.3198001) (-9.0885999) 15.7095599 28.0868901
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hr hv
      (-205.6628001) (-120.3111999) (-6.9101001) (-1.5043199) 5.3209799 10.2942901
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hu
      16.6893999 31.5810001 40.3099998 79.6860001 12.8922799 23.0657701
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hv
      (-32.8251001) (-18.5233999) 6.6719999 30.0570001 4.3667399 8.4539701
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
