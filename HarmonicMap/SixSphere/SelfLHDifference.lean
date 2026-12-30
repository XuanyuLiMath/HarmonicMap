module

public import HarmonicMap.Defs.SelfLH
import Mathlib.Tactic.Ring

/-!
# Removing the two low modes from the angular interaction

III.6B.1 of `main.tex`. For the high mean, both extra
terms on the right integrate to zero.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The correction to the pairing in (EV3) lies in the two low radial modes. -/
theorem self_lh_difference (ν : Measure ℝ) (S : 𝕄) (B : ℝ → 𝓑) :
    let W := selfModeContract (selfLBField S)
    let Y := fun t k => selfLHRem ν (fun z => B z k) t
    ∃ p q : 𝔽, ∀ (t : ℝ) (f : 𝔽), selfLCHigh S f t (B t) =
      216 * ⟪W, selfModeAxis f (Y t)⟫ + ⟪p, f⟫ + (t ^ 2 - 1 / 7) * ⟪q, f⟫ := by
  intro W Y
  let G := fun k (t : ℝ) => Real.sqrt (1 - t ^ 2) • B t k
  let A := fun k => ∫ z, G k z ∂ν
  let D := fun k => ∫ z, (z ^ 2 - 1 / 7 : ℝ) • G k z ∂ν
  let p := WithLp.toLp 2 (fun k => 216 * ⟪W, A k⟫)
  let q := WithLp.toLp 2 (fun k => 216 * (147 / 4 : ℝ) * ⟪W, D k⟫)
  refine ⟨p, q, fun t f => ?_⟩
  have hy (k : Fin 6) : Y t k = G k t - (A k + (147 / 4 * (t ^ 2 - 1 / 7)) • D k) := rfl
  change 216 * Real.sqrt (1 - t ^ 2) * ⟪W, selfModeAxis f (B t)⟫ = _
  simp only [selfModeAxis, inner_sum, real_inner_smul_right, PiLp.inner_apply p f,
    PiLp.inner_apply q f, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hy, inner_sub_right, inner_add_right, real_inner_smul_right]
  simp only [p, q, RCLike.inner_apply, conj_trivial, real_inner_smul_right]
  ring

end HarmonicMap
