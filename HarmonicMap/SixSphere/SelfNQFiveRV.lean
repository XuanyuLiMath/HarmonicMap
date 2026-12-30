module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The RV products at degree 5

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RY projections paired with the V triples at degree 5. -/
theorem self_nq_five_rv {r s u v : 𝓡}
    (hr : selfNFWithin r 53.69 54.09 478.55 478.95 752.71 753.11)
    (hs : selfNFWithin s 37.83 38.23 321.29 321.69 (-2033.77) (-2033.37))
    (hu : selfNFWithin u (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv : selfNFWithin v 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    (Real.sqrt 120)⁻¹ * selfNJDot r u ∈ Icc (-5.9829) 1.5871 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot r v ∈ Icc 1.9705 20.6602 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s u ∈ Icc (-14.9648) (-6.5783) ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s v ∈ Icc 4.9369 19.4412 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_sym_scale
      (-57.8763002) (-30.6032999) (-28.7370001) 9.5790001 21.0758799 38.4086101
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_sym_scale
      92.3467998 173.0880002 (-52.6845001) 62.2635001 (-18.0746402) (-9.0325199)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_sym_scale
      (-40.9061001) (-21.5630999) (-19.3014001) 6.4338001 (-103.7222701) (-56.9343599)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_sym_scale
      65.0675999 122.3360001 (-35.3859001) 41.8197002 24.4004399 48.8104801
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
