module

public import HarmonicMap.Defs.SelfChain
import HarmonicMap.Sphere.DirStep

/-!
# Degree membership along angular chains

III.2C.3, `main.tex` lines 11380–11402. Each lift starts at its primitive
and enters the next harmonic degree by a scaled directional projection.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- A primitive of transverse degree `p` is a harmonic of degree `p`. -/
theorem self_chain_base {a : 𝔽} {p : ℕ} {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    x ∈ sphericalHarmonic 5 p := by
  cases p with
  | zero => exact hx
  | succ p =>
    rw [selfChainBase] at hx
    exact hx.1

/-- The lift at its starting degree is the identity. -/
theorem self_chain_start (a : 𝔽) (p : ℕ) (x : 𝓛) : selfChainLift a p p x = x := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [selfChainLift, ite_eq_right (Nat.not_succ_le_self p), ContinuousLinearMap.id_apply]

/-- A lift above its starting degree is obtained by one normalized upward step. -/
theorem self_chain_lift (a : 𝔽) {i p : ℕ} (hp : p ≤ i) (x : 𝓛) :
    selfChainLift a p (i + 1) x =
      (selfChainWeight i p)⁻¹ • dirStep 5 (i + 1) a (selfChainLift a p i x) := by
  rw [selfChainLift, ite_eq_left hp, smul_apply, ContinuousLinearMap.comp_apply]

/-- Starting from a primitive, every lift in the chain lies in its designated degree. -/
theorem self_chain_mem {a : 𝔽} {i p : ℕ} (hp : p ≤ i) {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfChainLift a p i x ∈ sphericalHarmonic 5 i := by
  rcases hp.eq_or_lt with rfl | hlt
  · rw [self_chain_start]
    exact self_chain_base hx
  cases i with
  | zero => exact (Nat.not_lt_zero _ hlt).elim
  | succ i =>
    rw [self_chain_lift a (Nat.le_of_lt_succ hlt)]
    exact Submodule.smul_mem _ _ (dirStep_mem _ _ _)

end HarmonicMap
