module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The BK products at degree 3

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RN projections paired with the K triples at degree 3. -/
theorem self_nq_three_bk {r s u v : 𝓡}
    (hr : selfNFWithin r 129.19 129.59 13.85 14.25 21.69 22.09)
    (hs : selfNFWithin s 88.02 88.42 742.15 742.55 (-319.65) (-319.25))
    (hu : selfNFWithin u (-1.02) (-0.65) 0.086 0.258 (-0.172) (-0.1))
    (hv : selfNFWithin v (-3.12) (-2.13) (-0.354) (-0.077) 0.028 0.055) :
    selfNJDot r u ∈ Icc (-134.7903) (-82.4658) ∧
    selfNJDot r v ∈ Icc (-408.7581) (-275.026) ∧
    selfNJDot s u ∈ Icc 5.5613 189.3449 ∧
    selfNJDot s v ∈ Icc (-556.314) (-253.567) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nq_dot hr hu
      (-132.1818001) (-83.9734999) 1.1910998 3.6765001 (-3.7994801) (-2.1689999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hr hv
      (-404.3208001) (-275.1746998) (-5.0445001) (-1.0664498) 0.6073199 1.2149501
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hu
      (-90.1884001) (-57.2129999) 63.8248998 191.5779001 31.9249999 54.9798001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hv
      (-275.8704001) (-187.4825999) (-262.8627001) (-57.1455499) (-17.5807501) (-8.9389999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
