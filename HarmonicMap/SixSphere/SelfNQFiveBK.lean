module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The BK products at degree 5

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RN projections paired with the K triples at degree 5. -/
theorem self_nq_five_bk {r s u v : 𝓡}
    (hr : selfNFWithin r 21.64 22.04 211.9 212.3 14.4 14.8)
    (hs : selfNFWithin s 12.36 12.76 148.7 149.1 656.6 657)
    (hu : selfNFWithin u (-1.02) (-0.65) 0.086 0.258 (-0.172) (-0.1))
    (hv : selfNFWithin v (-3.12) (-2.13) (-0.354) (-0.077) 0.028 0.055) :
    selfNJDot r u ∈ Icc (-6.8032) 39.2676 ∧
    selfNJDot r v ∈ Icc (-143.516) (-61.5953) ∧
    selfNJDot s u ∈ Icc (-113.2312) (-35.226) ∧
    selfNJDot s v ∈ Icc (-74.208) (-1.6415) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nq_dot hr hu
      (-22.4808001) (-14.0659999) 18.2233998 54.7734001 (-2.5456001) (-1.4399999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hr hv
      (-68.7648001) (-46.0931998) (-75.1542001) (-16.3162999) 0.4031999 0.8140002
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hu
      (-13.0152001) (-8.0339999) 12.7881998 38.4678001 (-113.0040001) (-65.6599999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nq_dot hs hv
      (-39.8112001) (-26.3267999) (-52.7814001) (-11.4498999) 18.3847999 36.1350001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
