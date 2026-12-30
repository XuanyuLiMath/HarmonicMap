module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfChainInner
import HarmonicMap.SixSphere.SelfModeRaisingColumn
import HarmonicMap.SixSphere.SelfTransverseAxis
import HarmonicMap.SixSphere.SelfTransverseTangent
import Mathlib.Tactic.Ring

/-!
# The raising column on transverse chains

III.2C.3, `main.tex` lines 11377–11436. Pairing the raising input with
the axial components in the next degree gives the first column of (TM).
Different transverse degrees are orthogonal.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The first entry of (TM), including the new primitive of degree `i + 2`. -/
theorem self_transverse_aa {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ}
    (hp : p ≤ i + 1) (hr : r ≤ i + 2) {x y : 𝓛}
    (hx : x ∈ selfChainBase a p) (hy : y ∈ selfChainBase a r) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainRaise a i p x) (selfChainRaise a (i + 1) r y) =
    selfModeU i * selfTransverseA (i + 1) r * (w + d) * (if p = r then ⟪x, y⟫ else 0) := by
  calc
    _ = selfModeU i * (w + d) *
        ⟪selfChainLift a p (i + 1) x, selfModeAxis a (selfChainRaise a (i + 1) r y)⟫ :=
      self_mode_aa i (self_chain_mem hp hx) (self_chain_mem hr hy) a w d e
    _ = _ := by
      rw [self_transverse_raise ha (i := i + 1) hr hy, real_inner_smul_right]
      rcases hr.eq_or_lt with rfl | h
      · rw [selfTransverseA, self_chain_boundary (i + 1), zero_div]
        ring
      · rw [self_chain_inner ha hp (Nat.le_of_lt_succ h) hx hy]
        ring

/-- The tangential entry of the raising column has the negative coefficient `b₀`. -/
theorem self_transverse_an {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ}
    (hp : p ≤ i + 1) (hr : r ≤ i + 1) {x y : 𝓛}
    (hx : x ∈ selfChainBase a p) (hy : y ∈ selfChainBase a r) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainRaise a i p x) (selfChainTangent a (i + 1) r y) =
    -(selfModeU i * selfTransverseN (i + 1) r) / ((i : ℝ) + 1) *
      (w - (i + 1) * d) * (if p = r then ⟪x, y⟫ else 0) := by
  calc
    _ = -(selfModeU i / ((i : ℝ) + 1)) * (w - (i + 1) * d) *
        ⟪selfChainLift a p (i + 1) x, selfModeAxis a (selfChainTangent a (i + 1) r y)⟫ :=
      self_mode_an i (self_chain_mem hp hx) (self_transverse_tangent_mem hr hy)
        (self_transverse_tangent ha hr hy) a w d e
    _ = _ := by
      rw [self_transverse_axis_tangent ha hr hy, real_inner_smul_right,
        self_chain_inner ha hp hr hx hy]
      ring

/-- Both contractions enter the lowering row, whose absent component has zero weight. -/
theorem self_transverse_al {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ}
    (hp : p ≤ i + 1) (hr : r ≤ i + 1) {x y : 𝓛}
    (hx : x ∈ selfChainBase a p) (hy : y ∈ selfChainBase a r) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainRaise a i p x) (selfChainLower a (i + 1) r y) =
    2 * selfModeU i * selfTransverseL (i + 1) r / (((i : ℝ) + 1) * (i + 2)) *
      (w + ((i : ℝ) + 1) * (i + 2) / 2 * d + ((i : ℝ) + 3) * (i + 4) / 2 * e) *
      (if p = r then ⟪x, y⟫ else 0) := by
  rcases hr.eq_or_lt with rfl | h
  · simp [selfChainLower, selfModeInteraction, selfModeProduct, selfModeAxis,
      selfModeContract, self_transverse_lower_boundary]
  calc
    _ = (2 * selfModeU i / (((i : ℝ) + 1) * (i + 2))) *
        (w + ((i : ℝ) + 1) * (i + 2) / 2 * d + ((i : ℝ) + 3) * (i + 4) / 2 * e) *
        ⟪selfChainLift a p (i + 1) x, selfModeAxis a (selfChainLower a (i + 1) r y)⟫ := by
      rw [selfChainLower, ite_eq_left h, Nat.add_sub_cancel]
      exact self_mode_al i (self_chain_mem hp hx) (self_chain_mem (Nat.le_of_lt_succ h) hy) a w d e
    _ = _ := by
      rw [self_transverse_lower ha hr hy, real_inner_smul_right, self_chain_inner ha hp hr hx hy]
      ring

end HarmonicMap
