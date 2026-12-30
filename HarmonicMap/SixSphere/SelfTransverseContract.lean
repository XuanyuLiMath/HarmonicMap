module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfModeComponents
import HarmonicMap.SixSphere.SelfTransverseAxis
import Mathlib.Tactic.Positivity

/-!
# Vanishing contraction of the transverse residual

III.2C.3, `main.tex` lines 11377–11444. The two components removed
from the axial field account for both degrees of its contraction.
At a primitive the incoming coefficient is zero.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem transverse_contract_sub (b c d : Fin 6 → 𝓛) (s t : ℝ) :
    selfModeContract (b - (s • c + t • d)) =
      selfModeContract b - (s • selfModeContract c + t • selfModeContract d) := by
  simp only [selfModeContract, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    map_sub, map_add, map_smul, sum_sub_distrib, sum_add_distrib, smul_sum]

private theorem transverse_lower_contract {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ}
    (hp : p ≤ i + 1) {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfTransverseL (i + 1) p • selfModeContract (selfChainLower a (i + 1) p x) =
      dirStep 5 i a (selfChainLift a p (i + 1) x) := by
  rw [self_chain_down ha hp hx, self_transverse_lower_weight]
  rcases eq_or_lt_of_le hp with he | hl
  · subst p
    rw [self_chain_boundary, zero_div, zero_smul, zero_smul]
  · have hm := self_chain_mem (Nat.le_of_lt_succ hl) hx
    have hv : selfModeV (i + 1) ≠ 0 := by unfold selfModeV; positivity
    rw [selfChainLower, ite_eq_left hl, Nat.succ_sub_one, (self_mode_lower_component i hm).2.1,
      smul_smul, div_mul_cancel₀ _ hv]

private theorem transverse_raise_contract {a : 𝔽} {i p : ℕ}
    (hp : p ≤ i) {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfTransverseA i p • selfModeContract (selfChainRaise a i p x) =
      dirStep 5 (i + 1) a (selfChainLift a p i x) := by
  have hu : selfModeU i ≠ 0 := by unfold selfModeU; positivity
  have hr := (self_mode_raise_component i (self_chain_mem (Nat.le.step hp) hx)).2.1
  rw [selfChainRaise, hr, selfTransverseA, smul_smul, div_mul_cancel₀ _ hu,
    self_chain_up a hp]

private theorem transverse_boundary_add (u v : 𝓛) : u = u + selfTransverseL 0 0 • v := by
  rw [self_transverse_lower_boundary, zero_smul, add_zero]

private theorem transverse_contract_split {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ}
    (hp : p ≤ i) {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    sphereMul 5 a (selfChainLift a p i x) =
      dirStep 5 (i + 1) a (selfChainLift a p i x) +
        selfTransverseL i p • selfModeContract (selfChainLower a i p x) := by
  have hm := self_chain_mem hp hx
  cases i with
  | zero =>
    have hp₀ := Nat.eq_zero_of_le_zero hp
    subst p
    exact (sphereMul_zero_dirStep a a hm hm).1.trans
      (transverse_boundary_add _ (selfModeContract (selfChainLower a 0 0 x)))
  | succ i =>
    exact (sphereMul_eq_dirStep_add (l := i) a hm).1.trans
      (congrArg (dirStep 5 (i + 2) a (selfChainLift a p (i + 1) x) + ·)
        (transverse_lower_contract ha hp hx).symm)

/-- The residual of the two scalar projections is tangential, including degree zero. -/
theorem self_transverse_contract {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfModeContract (selfChainResidual a i p x) = 0 := by
  rw [selfChainResidual, transverse_contract_sub, self_mode_contract_axial,
    transverse_raise_contract hp hx, transverse_contract_split ha hp hx, sub_self]

end HarmonicMap
