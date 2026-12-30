module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfChainInner
import HarmonicMap.SixSphere.SelfModeLowerRow
import HarmonicMap.SixSphere.SelfTransverseAxis
import HarmonicMap.SixSphere.SelfTransverseTangent
import Mathlib.Tactic.Ring

/-!
# Tangential and lowering inputs in the last row of (TM)

III.2C.3, `main.tex` lines 11377–11440. The two remaining entries
of the lowering row are determined by the axial components of the
input modes. Distinct transverse degrees give zero pairings.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem lower_embed (a : 𝔽) {i p : ℕ} (hp : p < i + 1) (x : 𝓛) :
    selfChainLower a (i + 1) p x =
      selfModeEmbed (i + 1) (selfModeV (i + 1)) (selfChainLift a p i x) := by
  rw [selfChainLower, ite_eq_left hp, Nat.add_sub_cancel]

/-- The tangential-to-lowering entry, including the absent lowering output. -/
theorem self_transverse_nl {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ}
    (hp : p ≤ i) (hr : r ≤ i + 1) {x y : 𝓛}
    (hx : x ∈ selfChainBase a p) (hy : y ∈ selfChainBase a r) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainTangent a i p x) (selfChainLower a (i + 1) r y) =
    selfModeV (i + 1) * selfTransverseN i p / ((i : ℝ) + 4) *
      (w + (i + 4) * e) * (if p = r then ⟪x, y⟫ else 0) := by
  rcases hr.eq_or_lt with he | h
  · subst r
    have hn : p ≠ i + 1 := by omega
    simp [selfChainLower, selfModeInteraction, selfModeProduct, selfModeAxis, selfModeContract, hn]
  have hr' := Nat.le_of_lt_succ h
  calc
    _ = selfModeV (i + 1) / ((i : ℝ) + 4) * (w + (i + 4) * e) *
        ⟪selfChainLift a r i y, selfModeAxis a (selfChainTangent a i p x)⟫ := by
      rw [lower_embed a h]
      exact self_mode_nl i (self_transverse_tangent_mem hp hx) (self_transverse_tangent ha hp hx)
        (self_chain_mem hr' hy) a w d e
    _ = _ := by
      rw [self_transverse_axis_tangent ha hp hx, real_inner_smul_right, real_inner_comm,
        self_chain_inner ha hp hr' hx hy]
      ring

/-- The lowering-to-lowering entry vanishes if either lowering component is absent. -/
theorem self_transverse_ll {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ}
    (hp : p ≤ i) (hr : r ≤ i + 1) {x y : 𝓛}
    (hx : x ∈ selfChainBase a p) (hy : y ∈ selfChainBase a r) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainLower a i p x) (selfChainLower a (i + 1) r y) =
    selfModeV (i + 1) * selfTransverseL i p * (w + e) * (if p = r then ⟪x, y⟫ else 0) := by
  rcases hp.eq_or_lt with he | h
  · subst p
    simp [selfChainLower, selfModeInteraction, selfModeProduct, selfModeAxis, selfModeContract,
      self_transverse_lower_boundary]
  rcases hr.eq_or_lt with he | h'
  · subst r
    have hn : p ≠ i + 1 := by omega
    simp [selfChainLower, selfModeInteraction, selfModeProduct, selfModeAxis, selfModeContract, hn]
  have hr' := Nat.le_of_lt_succ h'
  calc
    _ = selfModeV (i + 1) * (w + e) *
        ⟪selfChainLift a r i y, selfModeAxis a (selfChainLower a i p x)⟫ := by
      cases i with
      | zero => exact (Nat.not_lt_zero _ h).elim
      | succ j =>
        rw [lower_embed a h, lower_embed a h']
        exact self_mode_ll j (self_chain_mem (Nat.le_of_lt_succ h) hx)
          (self_chain_mem hr' hy) a w d e
    _ = _ := by
      rw [self_transverse_lower ha hp hx, real_inner_smul_right, real_inner_comm,
        self_chain_inner ha hp hr' hx hy]
      ring

end HarmonicMap
