module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The NV products at degree 5

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The NY projections paired with the V triples at degree 5. -/
theorem self_nq_five_nv {r s u v : 𝓡}
    (hr : selfNFWithin r 42.07 42.47 355.37 355.77 377.93 378.33)
    (hs : selfNFWithin s 28.24 28.64 258.52 258.92 (-599.33) (-598.93))
    (hu : selfNFWithin u (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv : selfNFWithin v 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    (Real.sqrt 30)⁻¹ * selfNJDot r u ∈ Icc (-10.2621) 0.4439 ∧
    (Real.sqrt 30)⁻¹ * selfNJDot r v ∈ Icc 4.4082 32.4288 ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s u ∈ Icc (-14.012) (-5.055) ∧
    (Real.sqrt 30)⁻¹ * selfNJDot s v ∈ Icc 4.9802 25.5042 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_skew_scale
      (-45.4429001) (-23.9798998) (-21.3462001) 7.1154001 10.5820399 19.2948301
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_skew_scale
      72.3603999 135.9040001 (-39.1347001) 46.2501001 (-9.0799201) (-4.5351599)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_skew_scale
      (-30.6448002) (-16.0967998) (-15.5352001) 5.1784002 (-30.5658301) (-16.7700398)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_skew_scale
      48.5727998 91.6480002 (-28.4812001) 33.6596002 7.1871599 14.3839202
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
