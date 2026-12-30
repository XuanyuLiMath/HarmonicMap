module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The DK products at degree 5

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The NN projections paired with the K triples at degree 5. -/
theorem self_nq_five_dk {r s u v : 𝓡}
    (hr : selfNFWithin r 6.78 7.18 115.8 116.2 37.85 38.25)
    (hs : selfNFWithin s 2.48 2.88 47.6 48 199.46 199.86)
    (hu : selfNFWithin u (-1.02) (-0.65) 0.086 0.258 (-0.172) (-0.1))
    (hv : selfNFWithin v (-3.12) (-2.13) (-0.354) (-0.077) 0.028 0.055) :
    selfNJDot r u ∈ Icc (-3.944) 21.7878 ∧
    selfNJDot r v ∈ Icc (-62.4768) (-21.2541) ∧
    selfNJDot s u ∈ Icc (-33.2201) (-9.1738) ∧
    selfNJDot s v ∈ Icc (-20.3929) 2.0449 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nq_dot hr hu
      (-7.3236001) (-4.4069999) 9.9587998 29.9796001 (-6.5790001) (-3.7849999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hr hv
      (-22.4016001) (-14.4413999) (-41.1348001) (-8.9165998) 1.0597999 2.1037502
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hu
      (-2.9376001) (-1.6119999) 4.0935998 12.3840001 (-34.3759201) (-19.9459999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hv
      (-8.9856001) (-5.2823999) (-16.9920001) (-3.6651999) 5.5848799 10.9923001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
