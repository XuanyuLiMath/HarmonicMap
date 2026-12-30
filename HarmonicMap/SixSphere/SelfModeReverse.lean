module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfChainLift
import HarmonicMap.SixSphere.SelfModeLine
import HarmonicMap.SixSphere.SelfModeProductAxial
import HarmonicMap.SixSphere.SelfModeRaisingColumn
import HarmonicMap.SixSphere.SelfModeTriangle

/-!
# Reverse orthogonality for transverse chains

III.2C.3, `main.tex` lines 11418–11441. A tangential field with
vanishing axial component at the later degree pairs to zero with
the earlier axial field and with both projections subtracted from it.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Stated once for its uses here and in `SelfTransverseNext`. -/
theorem self_product_residual (a : 𝔽) (c b f g : Fin 6 → 𝓛) (t r s : ℝ) :
    selfModeProduct a c (t • (b - (r • f + s • g))) =
      t * (selfModeProduct a c b - (r * selfModeProduct a c f + s * selfModeProduct a c g)) := by
  simp only [selfModeProduct, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, real_inner_smul_right,
    inner_sub_right, inner_add_right, ← mul_sum, sum_sub_distrib, sum_add_distrib]

private theorem reverse_lower {a : 𝔽} {i p : ℕ} {c : Fin 6 → 𝓛}
    (hc : ∀ k, c k ∈ sphericalHarmonic 5 (i + 1)) (hz : selfModeContract c = 0)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfModeProduct a c (selfChainLower a i p x) = 0 := by
  by_cases h : p < i
  · cases i with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ j =>
      rw [self_mode_swap, ← self_mode_only_product, selfChainLower, ite_eq_left h]
      exact self_mode_ln j (self_chain_mem (Nat.le_of_lt_succ h) hx) hc hz _ _ _
  · simp [selfChainLower, h, selfModeProduct]

/-- Reverse orthogonality of a chain tangent to the later tangential complement. -/
theorem self_mode_reverse {a : 𝔽} {i p : ℕ} {c : Fin 6 → 𝓛}
    (hc : ∀ k, c k ∈ sphericalHarmonic 5 (i + 1)) (hz : selfModeContract c = 0)
    (ha : selfModeAxis a c = 0) (hp : p ≤ i) {x : 𝓛} (hx : x ∈ selfChainBase a p)
    (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a) (selfChainTangent a i p x) c = 0 := by
  have hA : selfModeProduct a c (selfChainRaise a i p x) = 0 := by
    rw [self_mode_swap, ← self_mode_only_product]
    have h := self_mode_an i (self_chain_mem (Nat.le_succ_of_le hp) hx) hc hz a 1 0 0
    rw [ha, inner_zero_right, mul_zero] at h
    exact h
  rw [self_mode_line, hz, ha, inner_zero_left, inner_zero_right, self_mode_swap,
    selfChainTangent, selfChainResidual, self_product_residual,
    self_mode_product_axial a (self_chain_mem hp hx), ha, map_zero, inner_zero_left,
    hA, reverse_lower hc hz hx]
  simp only [mul_zero, add_zero, sub_zero]

end HarmonicMap
