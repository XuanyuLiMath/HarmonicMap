module

public import HarmonicMap.Defs.SelfNU
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Tactic.Ring

/-!
# The skew row of the inverse form

III.7D.2 of `main.tex`. The skew row has no constant
shift. Its two signed projections enter through a single Schur
complement and the fifth-mode denominator.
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

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- Write the negative of the skew contribution as three squared costs. -/
theorem self_nx_expand {ν : Measure ℝ} {J : ℝ → 𝕄} {N₃ N₅ : 𝕄} {c : ℝ}
    (h : selfNUResult ν J N₃ N₅ c) (t : ℝ) :
    let D := 18.5 + 7.12 * t + 0.90 * selfMGC ^ 2 / selfMGD
    let k := 0.90 * selfMGC / D
    let Q := 18.5 + 0.90 * selfMGD - 0.90 * selfMGC * k
    (-(∑ i, ∑ j, selfMPResult ν 0.90 18.5 t 0 0 (fun z => J z i j))) =
      ‖N₃ + k • N₅‖ ^ 2 / (4 * Q) + ‖N₅‖ ^ 2 / (4 * D) +
        (∑ i, ∑ j, selfMOTail ν (fun z => J z i j)) / (4 * (18.5 + 38.72 * t)) := by
  intro D k Q
  simp only [self_ak_frobenius, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h₃, h₅⟩ := h.1 i j
  simp only [selfMPResult, mul_zero, add_zero, h₃, h₅, selfMPModes, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, D, k, Q, div_mul_eq_div_div_swap]
  ring

end HarmonicMap
