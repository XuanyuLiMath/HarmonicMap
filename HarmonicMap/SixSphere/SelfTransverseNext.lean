module

public import HarmonicMap.SixSphere.SelfTransverseAxis
import HarmonicMap.SixSphere.SelfModeTriangle
import HarmonicMap.SixSphere.SelfModeLowerRow
import HarmonicMap.SixSphere.SelfModeProductAxial
import HarmonicMap.SixSphere.SelfModeSelection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing tangential multiplication against the next residual

III.2C.3, `main.tex` lines 11418–11440. Only the axial component
of the input matters. The next raising term vanishes and removing
the lowering term produces the factor 1 − 1 / (i + 4).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem next_axial {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ}
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hp : p ≤ i + 1) {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfModeProduct a b (selfModeAxial a (selfChainLift a p (i + 1) x)) =
      selfChainWeight i p * ⟪selfChainLift a p i x, selfModeAxis a b⟫ := by
  rw [self_mode_product_axial a (self_chain_mem hp hx), self_chain_adjoint a
    (self_mode_axis_mem a hb) (self_chain_mem hp hx), real_inner_comm,
    self_chain_down ha hp hx, real_inner_smul_left]

private theorem lower_value (v l r y q : ℝ) (hv : v ≠ 0)
    (hl : l = v / r * y) : q / v * l = q / r * y := by
  rw [hl, ← mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hv]

private theorem lower_main {a : 𝔽} {i : ℕ}
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 i) (q : ℝ) :
    q / selfModeV (i + 1) * selfModeProduct a b (selfModeEmbed (i + 1) (selfModeV (i + 1)) φ) =
      q / ((i : ℝ) + 4) * ⟪φ, selfModeAxis a b⟫ := by
  have ht := self_mode_nl i hb hz hφ a 1 0 0
  dsimp only at ht
  rw [self_mode_only_product, mul_zero, add_zero, mul_one] at ht
  have hv : selfModeV (i + 1) ≠ 0 := by unfold selfModeV; positivity
  exact lower_value _ _ _ _ _ hv ht

private theorem next_lower {a : 𝔽} {i p : ℕ}
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) (hp : p ≤ i + 1) {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfTransverseL (i + 1) p * selfModeProduct a b (selfChainLower a (i + 1) p x) =
      selfChainWeight i p / ((i : ℝ) + 4) * ⟪selfChainLift a p i x, selfModeAxis a b⟫ := by
  refine (congrArg (· * selfModeProduct a b (selfChainLower a (i + 1) p x))
    (self_transverse_lower_weight i p)).trans ?_
  rcases eq_or_lt_of_le hp with h | h
  · subst p
    simp only [self_chain_boundary, zero_div, zero_mul]
  simp only [selfChainLower, h, ite_true, Nat.succ_sub_one]
  exact lower_main hb hz (self_chain_mem (Nat.le_of_lt_succ h) hx) _

private theorem product_residual (a : 𝔽) (b c d e : Fin 6 → 𝓛) (r s t : ℝ) :
    selfModeProduct a b (r • (c - (s • d + t • e))) = r * (selfModeProduct a b c -
      (s * selfModeProduct a b d + t * selfModeProduct a b e)) := by
  simp only [selfModeProduct, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    real_inner_smul_right, inner_sub_right, inner_add_right, ← mul_sum,
    sum_sub_distrib, sum_add_distrib]

/-- The middle output tested on any tangential input, including the new primitive. -/
theorem self_transverse_next {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ}
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) (hp : p ≤ i + 1) {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfModeProduct a b (selfChainTangent a (i + 1) p x) =
      (selfTransverseN (i + 1) p)⁻¹ *
        (selfChainWeight i p * (1 - 1 / ((i : ℝ) + 4)) *
          ⟪selfChainLift a p i x, selfModeAxis a b⟫) := by
  have he : selfModeProduct a b (selfChainRaise a (i + 1) p x) = 0 := by
    rw [← self_mode_only_product]
    exact self_mode_na i hb hz (self_chain_mem (Nat.le.step hp) hx) _ _ _
  rw [selfChainTangent, selfChainResidual, product_residual, he, mul_zero, zero_add,
    next_axial ha hb hp hx, next_lower hb hz hp hx]
  ring

end HarmonicMap
