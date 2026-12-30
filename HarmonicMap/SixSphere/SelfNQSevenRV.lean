module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The RV products at degree 7

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RY projections paired with the V triples at degree 7. -/
theorem self_nq_seven_rv {r s u v : 𝓡}
    (hr : selfNFWithin r 20.739 20.751 132.77 132.82 594.9 595.18)
    (hs : selfNFWithin s 15.166 15.178 94.163 94.213 428.88 429.16)
    (hu : selfNFWithin u (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv : selfNFWithin v 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    (Real.sqrt 120)⁻¹ * selfNJDot r u ∈ Icc (-1.2339) 1.9345 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot r v ∈ Icc 0.6185 6.9864 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s u ∈ Icc (-0.9025) 1.381 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s v ∈ Icc 0.4948 5.0822 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_sym_scale
      (-22.2035702) (-11.8212299) (-7.9692001) 2.6564001 16.6571999 30.3541801
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_sym_scale
      35.6710799 66.4032002 (-14.6102001) 17.2666001 (-14.2843201) (-7.1387999)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_sym_scale
      (-16.2404602) (-8.6446199) (-5.6527801) 1.8842601 12.0086399 21.8871602
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_sym_scale
      26.0855199 48.5696002 (-10.3634301) 12.2476901 (-10.2998402) (-5.1465599)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
