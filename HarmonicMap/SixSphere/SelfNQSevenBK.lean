module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The BK products at degree 7

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RN projections paired with the K triples at degree 7. -/
theorem self_nq_seven_bk {r s u v : 𝓡}
    (hr : selfNFWithin r 8.545 8.557 53.571 53.621 258.06 258.34)
    (hs : selfNFWithin s 5.171 5.183 31.422 31.472 186.46 186.74)
    (hu : selfNFWithin u (-1.02) (-0.65) 0.086 0.258 (-0.172) (-0.1))
    (hv : selfNFWithin v (-3.12) (-2.13) (-0.354) (-0.077) 0.028 0.055) :
    selfNJDot r u ∈ Icc (-48.5557) (-17.5259) ∧
    selfNJDot r v ∈ Icc (-38.4541) (-8.117) ∧
    selfNJDot s u ∈ Icc (-34.7038) (-13.8872) ∧
    selfNJDot s v ∈ Icc (-22.0913) (-3.1629) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nq_dot hr hu
      (-8.7281401) (-5.5542499) 4.6071058 13.8342182 (-44.4344801) (-25.8059999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hr hv
      (-26.6978402) (-18.2008499) (-18.9818341) (-4.1249669) 7.2256799 14.2087001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hu
      (-5.2866601) (-3.3611499) 2.7022919 8.1197761 (-32.1192801) (-18.6459999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hv
      (-16.1709601) (-11.0142299) (-11.1410881) (-2.4194938) 5.2208799 10.2707001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
