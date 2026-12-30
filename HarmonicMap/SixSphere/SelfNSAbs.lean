module

public import HarmonicMap.Defs.SelfNS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seventh coefficient bounds in the matrix remainder

III.7B.8 of `main.tex`. Use separate absolute values for the two
orders of a mixed product.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

private theorem ns_abs {x : 𝓒} {a b c d e f g h A B C : ℝ}
    (hx : selfNRWithin x a b c d e f g h)
    (ha : -A ≤ a) (hb : b ≤ A) (hg : -C ≤ g) (hh : h ≤ C)
    (hc : -c - e ≤ B) (hd : -c + f ≤ B) (he : d - e ≤ B) (hf : d + f ≤ B) :
    selfNSAbs x A B C := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  refine ⟨abs_le.mpr ⟨ha.trans h₁.1, h₁.2.trans hb⟩, ?_,
    abs_le.mpr ⟨hg.trans h₄.1, h₄.2.trans hh⟩⟩
  cases le_total 0 x.2.1 with
  | inl hp =>
    rw [abs_of_nonneg hp, add_comm, ← le_sub_iff_add_le]
    apply abs_le.mpr
    constructor <;> linarith only [h₂.2, h₃.1, h₃.2, he, hf]
  | inr hp =>
    rw [abs_of_nonpos hp, add_comm, ← le_sub_iff_add_le]
    apply abs_le.mpr
    constructor <;> linarith only [h₂.1, h₃.1, h₃.2, hc, hd]

/-- The absolute triples on RY, RA, RN, NY and NN at degree seven. -/
theorem self_ns_abs {U A B V D : 𝓒}
    (hU : selfNRWithin U (-1.2339) 1.9345 0.6185 6.9864 (-0.9025) 1.381 0.4948 5.0822)
    (hA : selfNRWithin A 8.6308 17.2475 (-1.6196) 2.8831 (-1.6771) 3.2425 0.7125 3.7311)
    (hB : selfNRWithin B (-48.5557) (-17.5259) (-38.4541)
      (-8.117) (-34.7038) (-13.8872) (-22.0913) (-3.1629))
    (hV : selfNRWithin V (-1.9608) 2.8685 0.9739 10.7646 (-1.2255) 2.2547 0.6268 7.4827)
    (hD : selfNRWithin D (-24.2277) (-10.4039) (-14.1651)
      (-1.9679) (-9.7963) (-4.2905) (-5.0946) (-0.4147)) :
    selfNSAbs U 1.96 8.50 5.15 ∧ selfNSAbs A 17.4 6.4 3.8 ∧ selfNSAbs B 49 74 23 ∧
    selfNSAbs V 2.94 13.2 7.6 ∧ selfNSAbs D 25 25 5.3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ns_abs hU <;> norm_num
  · apply ns_abs hA <;> norm_num
  · apply ns_abs hB <;> norm_num
  · apply ns_abs hV <;> norm_num
  · apply ns_abs hD <;> norm_num

end HarmonicMap
