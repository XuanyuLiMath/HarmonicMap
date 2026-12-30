module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The RU products at degree 7

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RY projections paired with the U triples at degree 7. -/
theorem self_nq_seven_ru {r s u v : 𝓡}
    (hr : selfNFWithin r 20.739 20.751 132.77 132.82 594.9 595.18)
    (hs : selfNFWithin s 15.166 15.178 94.163 94.213 428.88 429.16)
    (hu : selfNFWithin u 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hv : selfNFWithin v (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0) :
    (Real.sqrt 120)⁻¹ * selfNJDot r u ∈ Icc (-0.5078) 1.0269 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot r v ∈ Icc (-0.5244) (-0.1354) ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s u ∈ Icc (-0.3477) 0.7529 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s v ∈ Icc (-0.3808) (-0.1005) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_sym_scale
      0.2696069 1.0375502 (-17.1337801) (-10.6215999) 11.3030998 20.8313001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_sym_scale
      (-4.2954571) (-2.2812899) (-1.3282001) 0.7969201 (-0.1190361) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_sym_scale
      0.1971579 0.7589002 (-12.1534771) (-7.5330399) 8.1487198 15.0206002
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_sym_scale
      (-3.1418461) (-1.6682599) (-0.9421301) 0.5652781 (-0.0858321) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
