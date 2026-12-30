module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfChainLift
import HarmonicMap.SixSphere.SelfModeAxis
import HarmonicMap.SixSphere.SelfModeComponents
import HarmonicMap.SixSphere.SelfModeWeights
import HarmonicMap.SixSphere.SelfTransverseAxis
import Mathlib.Tactic.Linarith

/-!
# Harmonic degrees of transverse coordinates

III.2C.3, `main.tex` lines 11377–11444. Both projections and the
normalized residual have the same vector degree. The axial component
of the residual is determined by the two projection weights.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The raising coordinate includes the boundary primitive of degree i + 1. -/
theorem self_transverse_raise_mem {a : 𝔽} {i p : ℕ} (hp : p ≤ i + 1)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    ∀ k, selfChainRaise a i p x k ∈ sphericalHarmonic 5 i :=
  (self_mode_raise_component i (self_chain_mem hp hx)).1

/-- The lowering coordinate is zero at the start of the scalar chain. -/
theorem self_transverse_lower_mem {a : 𝔽} {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    ∀ k, selfChainLower a i p x k ∈ sphericalHarmonic 5 i := by
  rcases hp.eq_or_lt with rfl | hlt
  · rw [selfChainLower, ite_eq_right (lt_irrefl _)]
    exact fun _ => Submodule.zero_mem _
  cases i with
  | zero => exact (Nat.not_lt_zero _ hlt).elim
  | succ i =>
    rw [selfChainLower, ite_eq_left hlt]
    exact (self_mode_lower_component i (self_chain_mem (Nat.le_of_lt_succ hlt) hx)).1

/-- Subtracting the raising and lowering projections preserves degree. -/
theorem self_transverse_residual_mem {a : 𝔽} {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    ∀ k, selfChainResidual a i p x k ∈ sphericalHarmonic 5 i := by
  intro k
  simp only [selfChainResidual, selfModeAxial, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (self_chain_mem hp hx)) ?_
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (self_transverse_raise_mem (Nat.le_succ_of_le hp) hx k))
    (Submodule.smul_mem _ _ (self_transverse_lower_mem hp hx k))

/-- Normalizing the tangential residual preserves degree even at zero weight. -/
theorem self_transverse_tangent_mem {a : 𝔽} {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    ∀ k, selfChainTangent a i p x k ∈ sphericalHarmonic 5 i := by
  intro k
  rw [selfChainTangent, Pi.smul_apply]
  exact Submodule.smul_mem _ _ (self_transverse_residual_mem hp hx k)

private theorem axis_residual (a : 𝔽) (b c d : Fin 6 → 𝓛) (r s : ℝ) :
    selfModeAxis a (b - (r • c + s • d)) =
      selfModeAxis a b - (r • selfModeAxis a c + s • selfModeAxis a d) := by
  simp only [selfModeAxis, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_sub, smul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum, smul_comm r, smul_comm s]

private theorem residual_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r t s : ℝ) (f : V) (h : r ^ 2 + t ^ 2 + s ^ 2 = 1) :
    f - (r • r • f + s • s • f) = t ^ 2 • f := by
  have ht : t ^ 2 = 1 - (r ^ 2 + s ^ 2) := by linarith only [h]
  rw [ht, sub_smul, one_smul, add_smul]
  simp only [sq, smul_smul]

/-- The remaining axial coefficient is the square of the tangential weight. -/
theorem self_transverse_axis_residual {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfModeAxis a (selfChainResidual a i p x) =
      selfTransverseN i p ^ 2 • selfChainLift a p i x := by
  rw [selfChainResidual, axis_residual, self_mode_axis_axial a ha,
    self_transverse_raise ha (Nat.le_succ_of_le hp) hx, self_transverse_lower ha hp hx]
  exact residual_smul (selfTransverseA i p) (selfTransverseN i p) (selfTransverseL i p) _
    (self_mode_weights i p hp)

end HarmonicMap
