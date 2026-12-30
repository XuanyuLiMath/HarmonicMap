module

public import HarmonicMap.Defs.SelfLS
public import HarmonicMap.SixSphere.SelfWGLinear
import Mathlib.Tactic.Ring

/-!
# The normalized lowering map on the linear field

III.6B.3 of `main.tex`. The normalization of the lowering
coordinate is fixed throughout the source decomposition.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The lowering map is continuous and linear on its vector argument. -/
theorem self_ls_line : ∃ L : 𝔽 →L[ℝ] 𝓛, ∀ x, L x = selfLSLine x := by
  have ha (a b : 𝔽) : selfLALinear (a + b) = selfLALinear a + selfLALinear b := by
    simpa only [selfLALinear, one_smul] using self_wg_linear_add a b 1 1
  have hs (c : ℝ) (a : 𝔽) : selfLALinear (c • a) = c • selfLALinear a := by
    simpa only [selfLALinear, zero_smul, add_zero] using self_wg_linear_add a a c 0
  let L : 𝔽 →L[ℝ] 𝓛 := LinearMap.toContinuousLinearMap
    { toFun := selfLALinear, map_add' := ha, map_smul' := hs }
  exact ⟨Real.sqrt 6 • L, fun _ => rfl⟩

/-- The product pairing respects addition and multiplication by a real number. -/
theorem self_ls_pair (f g x : 𝓢) (t : ℝ) :
    selfLSPair (f + t • g) x = selfLSPair f x + t * selfLSPair g x := by
  change ⟪f.1 + t • g.1, x.1⟫ + ⟪f.2.1 + t • g.2.1, x.2.1⟫ +
    (∑ i, ⟪f.2.2 i + t • g.2.2 i, x.2.2 i⟫) = _
  simp only [selfLSPair, inner_add_left, real_inner_smul_left, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

end HarmonicMap
