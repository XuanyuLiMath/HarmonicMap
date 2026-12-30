module

public import HarmonicMap.Defs.SelfMode

/-!
# Additivity of the angular interaction

III.2C.3, `main.tex` lines 11336–11442. These formulas distribute
the three pairings over sums of vector harmonics, including empty sums.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


variable (w d e : 𝔽)

/-- A missing input contributes nothing. -/
theorem self_mode_zero_left (c : Fin 6 → 𝓛) :
    selfModeInteraction w d e 0 c = 0 := by
  simp [selfModeInteraction, selfModeProduct, selfModeAxis, selfModeContract]

/-- A missing output contributes nothing. -/
theorem self_mode_zero_right (b : Fin 6 → 𝓛) :
    selfModeInteraction w d e b 0 = 0 := by
  simp [selfModeInteraction, selfModeProduct, selfModeAxis, selfModeContract]

private theorem rearrange (a b c d e f : ℝ) :
    a + b + (c + d) + (e + f) = a + c + e + (b + d + f) := by
  ac_rfl

/-- Addition of inputs. -/
theorem self_mode_add_left (b c f : Fin 6 → 𝓛) :
    selfModeInteraction w d e (b + c) f =
      selfModeInteraction w d e b f + selfModeInteraction w d e c f := by
  simp only [selfModeInteraction, selfModeProduct, selfModeAxis, selfModeContract,
    Pi.add_apply, map_add, smul_add, sum_add_distrib, inner_add_left, inner_add_right]
  exact rearrange _ _ _ _ _ _

/-- Addition of outputs. -/
theorem self_mode_add_right (b c f : Fin 6 → 𝓛) :
    selfModeInteraction w d e b (c + f) =
      selfModeInteraction w d e b c + selfModeInteraction w d e b f := by
  simp only [selfModeInteraction, selfModeProduct, selfModeAxis, selfModeContract,
    Pi.add_apply, map_add, smul_add, sum_add_distrib, inner_add_left, inner_add_right]
  exact rearrange _ _ _ _ _ _

/-- A finite sum of inputs. -/
theorem self_mode_sum_left (s : Finset ℕ) (b : ℕ → Fin 6 → 𝓛) (c : Fin 6 → 𝓛) :
    selfModeInteraction w d e (∑ p ∈ s, b p) c =
      ∑ p ∈ s, selfModeInteraction w d e (b p) c := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, self_mode_zero_left]
  | @insert a s h ih => rw [sum_insert h, sum_insert h, self_mode_add_left, ih]

/-- A finite sum of outputs. -/
theorem self_mode_sum_right (s : Finset ℕ) (b : Fin 6 → 𝓛) (c : ℕ → Fin 6 → 𝓛) :
    selfModeInteraction w d e b (∑ p ∈ s, c p) =
      ∑ p ∈ s, selfModeInteraction w d e b (c p) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, self_mode_zero_right]
  | @insert a s h ih => rw [sum_insert h, sum_insert h, self_mode_add_right, ih]

end HarmonicMap
