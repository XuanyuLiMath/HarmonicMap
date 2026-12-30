module

public import HarmonicMap.Defs.SelfTransverse
public import HarmonicMap.SixSphere.SelfModeAxis
public import HarmonicMap.SixSphere.SelfChainDown
import Mathlib.Tactic.Ring

/-!
# Axial components on a transverse chain

III.2C.3, `main.tex` lines 11377–11444. The descending and ascending
scalar steps give the two exterior coefficients of the axial field,
including the absent lowering component at the start of each chain.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- At a successor degree the lowering weight uses the preceding scalar step. -/
theorem self_transverse_lower_weight (i p : ℕ) :
    selfTransverseL (i + 1) p = selfChainWeight i p / selfModeV (i + 1) := by
  unfold selfTransverseL selfChainWeight
  congr 2
  push_cast
  ring

/-- The lowering component is absent at the primitive degree. -/
theorem self_transverse_lower_boundary (i : ℕ) : selfTransverseL i i = 0 := by
  simp [selfTransverseL]

/-- The axial component of a raising vector, including the new primitive at degree `i + 1`. -/
theorem self_transverse_raise {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i + 1)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfModeAxis a (selfChainRaise a i p x) =
      selfTransverseA i p • selfChainLift a p i x := by
  rw [selfChainRaise, self_mode_axis_embed, self_chain_down ha hp hx, smul_smul,
    selfTransverseA, div_eq_mul_inv, mul_comm]

/-- The axial component of a lowering vector vanishes when the incoming step is absent. -/
theorem self_transverse_lower {a : 𝔽} (_ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (_hx : x ∈ selfChainBase a p) :
    selfModeAxis a (selfChainLower a i p x) =
      selfTransverseL i p • selfChainLift a p i x := by
  rcases eq_or_lt_of_le hp with h | h
  · subst p
    simp [selfChainLower, selfModeAxis, self_transverse_lower_boundary]
  · cases i with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ i =>
      rw [selfChainLower, ite_eq_left h, Nat.succ_sub_one, self_mode_axis_embed,
        self_chain_up a (Nat.le_of_lt_succ h), smul_smul, self_transverse_lower_weight,
        div_eq_mul_inv, mul_comm]

end HarmonicMap
