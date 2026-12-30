module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The DK products at degree 3

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The NN projections paired with the K triples at degree 3. -/
theorem self_nq_three_dk {r s u v : 𝓡}
    (hr : selfNFWithin r 83.18 83.58 16.45 16.85 93.21 93.61)
    (hs : selfNFWithin s 34.62 35.02 210.97 211.37 (-40.48) (-40.08))
    (hu : selfNFWithin u (-1.02) (-0.65) 0.086 0.258 (-0.172) (-0.1))
    (hv : selfNFWithin v (-3.12) (-2.13) (-0.354) (-0.077) 0.028 0.055) :
    selfNJDot r u ∈ Icc (-99.938) (-59.0405) ∧
    selfNJDot r v ∈ Icc (-264.1248) (-173.2913) ∧
    selfNJDot s u ∈ Icc (-13.5691) 38.9932 ∧
    selfNJDot s v ∈ Icc (-186.3139) (-91.1074) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nq_dot hr hu
      (-85.2516001) (-54.0669999) 1.4146998 4.3473002 (-16.1009201) (-9.3209999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hr hv
      (-260.7696002) (-177.1733999) (-5.9649001) (-1.2666498) 2.6098799 5.1485501
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hu
      (-35.7204002) (-22.5029999) 18.1434199 54.5334601 4.0079999 6.9625601
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hv
      (-109.2624002) (-73.7405998) (-74.8249801) (-16.2446899) (-2.2264001) (-1.1222398)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
