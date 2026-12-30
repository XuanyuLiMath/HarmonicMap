module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The AJ products at degree 5

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RA projections paired with the J triples at degree 5. -/
theorem self_nq_five_aj {r s u v : 𝓡}
    (hr : selfNFWithin r (-0.53) (-0.13) 67.59 67.99 47.06 47.46)
    (hs : selfNFWithin s (-2.26) (-1.86) (-0.57) (-0.17) (-43.16) (-42.76))
    (hu : selfNFWithin u 1.82 3.3 (-1.14) (-0.58) 0.124 0.221)
    (hv : selfNFWithin v (-3.43) (-2.02) (-0.43) (-0.096) 0.042 0.081) :
    selfNJDot r u ∈ Icc (-73.4223) (-28.95) ∧
    selfNJDot r v ∈ Icc (-26.9967) (-0.8263) ∧
    selfNJDot s u ∈ Icc (-16.8979) (-8.0375) ∧
    selfNJDot s v ∈ Icc 0.2774 6.2011 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nq_dot hr hu
      (-1.7490001) (-0.2365999) (-77.5086001) (-39.2021999) 5.8354399 10.4886601
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hr hv
      0.2625999 1.8179001 (-29.2357001) (-6.4886399) 1.9765199 3.8442601
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hu
      (-7.4580001) (-3.3851999) 0.0985999 0.6498001 (-9.5383601) (-5.3022398)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hv
      3.7571999 7.7518001 0.0163199 0.2451001 (-3.4959601) (-1.7959199)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
