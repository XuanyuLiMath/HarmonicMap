module

public import HarmonicMap.SixSphere.SelfBlockRaising
public import HarmonicMap.SixSphere.SelfBlockLower
public import HarmonicMap.SixSphere.SelfBlockTriangle

/-!
# The diagonal blocks of the angular form

III.2C.3, `main.tex` lines 11380–11440. Distinct transverse degrees
give zero. The diagonal form has precisely the six terms of (TM).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


/-- The full angular interaction on two transverse blocks. -/
theorem self_block_pair {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ} {x y : Fin 3 → 𝓛}
    (hx : selfBlockValid a i p x) (hy : selfBlockValid a (i + 1) r y) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfBlockField a i p x) (selfBlockField a (i + 1) r y) =
        if p = r then selfBlockForm i p w d e x y else 0 := by
  simp only [selfBlockField, self_mode_add_left]
  simp only [self_mode_add_right,
    self_block_aa ha hx hy, self_block_an ha hx hy, self_block_al ha hx hy,
    self_block_na hx hy ha, self_block_nn ha hx hy, self_block_nl ha hx hy,
    self_block_la hx hy, self_block_ln hx hy ha, self_block_ll ha hx hy, zero_add]
  by_cases h : p = r
  · subst r
    simp only [ite_true, selfBlockForm, add_assoc]
  · simp only [ite_eq_right h, mul_zero, add_zero]

end HarmonicMap
