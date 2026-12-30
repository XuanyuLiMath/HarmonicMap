module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The NU products at degree 5

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The NY projections paired with the U triples at degree 5. -/
theorem self_nq_five_nu {r s u v : 𝓡}
    (hr : selfNFWithin r 42.07 42.47 355.37 355.77 377.93 378.33)
    (hs : selfNFWithin s 28.24 28.64 258.52 258.92 (-599.33) (-598.93))
    (hu : selfNFWithin u 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hv : selfNFWithin v (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0) :
    (Real.sqrt 30)⁻¹ * selfNJDot r u ∈ Icc (-6.9684) (-2.3851) ∧
    (Real.sqrt 30)⁻¹ * selfNJDot r v ∈ Icc (-2.2686) (-0.455) ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s u ∈ Icc (-9.861) (-5.592) ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s v ∈ Icc (-1.5553) (-0.2615) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_skew_scale
      0.5469099 2.1235001 (-45.8943301) (-28.4295999) 7.1806699 13.2415501
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_skew_scale
      (-8.7912901) (-4.6276999) (-3.5577001) 2.1346201 (-0.0756661) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_skew_scale
      0.3671198 1.4320002 (-33.4006801) (-20.6815999) (-20.9765502) (-11.3796698)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_skew_scale
      (-5.9284801) (-3.1063999) (-2.5892002) 1.5535202 (-0.0000001) 0.1198662
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
