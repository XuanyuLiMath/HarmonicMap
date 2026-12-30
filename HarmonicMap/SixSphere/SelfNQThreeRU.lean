module

public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.NormNum

/-!
# The RU products at degree 3

III.7B.7 of `main.tex`. Keep the signed products in the order
bb, bv, vb, vv until the final combinations.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The RY projections paired with the U triples at degree 3. -/
theorem self_nq_three_ru {r s u v : 𝓡}
    (hr : selfNFWithin r 281.73 282.13 871.69 872.09 (-394.92) (-394.52))
    (hs : selfNFWithin s 163.36 163.76 (-2185.55) (-2185.15) 631.72 632.12)
    (hu : selfNFWithin u 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hv : selfNFWithin v (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0) :
    (Real.sqrt 120)⁻¹ * selfNJDot r u ∈ Icc (-11.1974) (-5.7623) ∧
    (Real.sqrt 120)⁻¹ * selfNJDot r v ∈ Icc (-6.1275) (-2.344) ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s u ∈ Icc 17.2475 28.5044 ∧
    (Real.sqrt 120)⁻¹ * selfNJDot s v ∈ Icc (-4.3032) 0.3549 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_nn_dot hr hu self_nq_sym_scale
      3.6624899 14.1065001 (-112.4996101) (-69.7351999) (-13.8222002) (-7.4958799)
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hr hv self_nq_sym_scale
      (-58.4009101) (-30.9902999) (-8.7209001) 5.2325401 (-0.0000001) 0.0789842
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hu self_nq_sym_scale
      2.1236799 8.1880001 174.8119999 281.9359502 12.0026799 22.1242002
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]
  · refine self_nn_dot hs hv self_nq_sym_scale
      (-33.8983201) (-17.9695999) (-13.1133001) 21.8555002 (-0.1264241) 0.0000001
      ?_ ?_ ?_ ?_ <;> norm_num [selfNNRange, mem_Icc]

end HarmonicMap
