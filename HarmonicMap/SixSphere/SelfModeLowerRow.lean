module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeComponents
import HarmonicMap.SixSphere.SelfModeDirectional
import HarmonicMap.SixSphere.SelfModeLine
import HarmonicMap.SixSphere.SelfModeSelection
import HarmonicMap.SixSphere.SelfModeTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tangential and lowering inputs in the last row of (TM)

III.2C.3, `main.tex` lines 11380–11436. In both entries the earlier
contraction has zero pairing with the later field. The signed identity
recovers the product from the remaining contraction.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The tangential-to-lowering entry has eigenvalue difference `i + 4`. -/
theorem self_mode_nl (i : ℕ) {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) {ψ : 𝓛} (hψ : ψ ∈ sphericalHarmonic 5 i)
    (a : 𝔽) (w d e : ℝ) :
    let c := selfModeEmbed (i + 1) (selfModeV (i + 1)) ψ
    selfModeInteraction (w • a) (d • a) (e • a) b c =
      selfModeV (i + 1) / ((i : ℝ) + 4) * (w + (i + 4) * e) * ⟪ψ, selfModeAxis a b⟫ := by
  intro c
  have hC := self_mode_lower_component i hψ
  have hc : selfModeContract c = selfModeV (i + 1) • ψ := hC.2.1
  have hs := self_mode_signed_pair (b := b) (c := c)
    (self_mode_tangent_component i hb hz) hC.2.2.2 a
  rw [hz, inner_zero_left, sub_zero, hc, real_inner_smul_left,
    show (i : ℝ) + 5 - 1 = i + 4 by ring] at hs
  have ht : selfModeProduct a b c =
      selfModeV (i + 1) * ⟪ψ, selfModeAxis a b⟫ / ((i : ℝ) + 4) := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact hs
  rw [self_mode_line, ht, hz, inner_zero_left, hc, real_inner_smul_left]
  field_simp
  ring

/-- The lowering-to-lowering entry has eigenvalue difference one. -/
theorem self_mode_ll (j : ℕ) {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 j)
    (hψ : ψ ∈ sphericalHarmonic 5 (j + 1)) (a : 𝔽) (w d e : ℝ) :
    let b := selfModeEmbed (j + 1) (selfModeV (j + 1)) φ
    let c := selfModeEmbed (j + 2) (selfModeV (j + 2)) ψ
    selfModeInteraction (w • a) (d • a) (e • a) b c =
      selfModeV (j + 2) * (w + e) * ⟪ψ, selfModeAxis a b⟫ := by
  intro b c
  have hB := self_mode_lower_component j hφ
  have hC := self_mode_lower_component (j + 1) hψ
  have hb : selfModeContract b ∈ sphericalHarmonic 5 j := by
    rw [show selfModeContract b = selfModeV (j + 1) • φ from hB.2.1]
    exact Submodule.smul_mem _ _ hφ
  have hc : selfModeContract c = selfModeV (j + 2) • ψ := hC.2.1
  have hz := self_mode_selection a (b := b) (c := c) (show j ≠ j + 2 by omega) hb hC.1
  have hs := self_mode_signed_pair (b := b) (c := c) hB.2.2.2 hC.2.2.2 a
  have he : ((j + 1 : ℕ) : ℝ) + 5 - ((j : ℝ) + 5) = 1 := by
    push_cast
    ring
  rw [hz, sub_zero, hc, real_inner_smul_left, he, one_mul] at hs
  rw [self_mode_line, hs, hz, hc, real_inner_smul_left]
  ring

end HarmonicMap
