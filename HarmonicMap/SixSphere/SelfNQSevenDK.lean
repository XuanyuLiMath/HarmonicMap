module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The DK products at degree 7

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The NN projections paired with the K triples at degree 7. -/
theorem self_nq_seven_dk {r s u v : 𝓡}
    (hr : selfNFWithin r 3.582 3.594 18.451 18.501 128.49 128.77)
    (hs : selfNFWithin s 1.304 1.316 6.88 6.93 52.31 52.59)
    (hu : selfNFWithin u (-1.02) (-0.65) 0.086 0.258 (-0.172) (-0.1))
    (hv : selfNFWithin v (-3.12) (-2.13) (-0.354) (-0.077) 0.028 0.055) :
    selfNJDot r u ∈ Icc (-24.2277) (-10.4039) ∧
    selfNJDot r v ∈ Icc (-14.1651) (-1.9679) ∧
    selfNJDot s u ∈ Icc (-9.7963) (-4.2905) ∧
    selfNJDot s v ∈ Icc (-5.0946) (-0.4147) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nq_dot hr hu
      (-3.6658801) (-2.3282999) 1.5867858 4.7732581 (-22.1484401) (-12.8489999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hr hv
      (-11.2132801) (-7.6296599) (-6.5493541) (-1.4207269) 3.5977199 7.0823502
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hu
      (-1.3423202) (-0.8475999) 0.5916799 1.7879401 (-9.0454801) (-5.2309999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hv
      (-4.1059201) (-2.7775199) (-2.4532201) (-0.5297599) 1.4646799 2.8924502
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
