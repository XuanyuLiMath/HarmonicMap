module

public import HarmonicMap.Defs.SelfLA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The two columns of the even adjacent coefficients

III.6A.3–4 of `main.tex`. Combine J and M before expanding the polynomial
in the squared radius. The transfer identities are vector equalities.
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

/-- The odd powers of the radius cancel in U. -/
theorem self_la_coefficients (b v : 𝔽) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    J + selfLAM b v t = selfLAU b v t := by
  intro r J
  have hr : r ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht)))
  have h₁ : selfWJCoeffB r + selfOCFiveMB r = selfLAUB (1 - t ^ 2) := by
    rw [← hr]
    unfold selfWJCoeffB selfWJD selfOCFiveMB selfLAUB
    ring
  have h₂ : selfWJCoeffV r + selfOCFiveMV r = selfLAUV (1 - t ^ 2) := by
    rw [← hr]
    unfold selfWJCoeffV selfWJD selfOCFiveMV selfLAUV
    ring
  unfold selfLAU
  rw [← h₁, ← h₂]
  change J + (selfOCFiveMB r • b + selfOCFiveMV r • v) = _
  unfold J
  module

/-- The radial divergence identity and the two changes of derivative placement. -/
theorem self_la_divergence (b v : 𝔽) (t : ℝ) :
    let B := (1 - 7 * t ^ 2) • selfPairD b v t + (12 * t ^ 2 * (1 - t ^ 2)) • b
    selfPairP b v t - (3 : ℝ) • selfPairDOne b v t = -B ∧
      selfLAGDual b v t = selfLAG b v t + (2 : ℝ) • B ∧
      selfLAHDual b v t = selfLAH b v t - (2 : ℝ) • B := by
  intro B
  have h₁ : selfPairP b v t - (3 : ℝ) • selfPairDOne b v t = -B := by
    unfold B selfPairP selfPairDOne selfPairD
    module
  have h₂ : B = (3 : ℝ) • selfPairDOne b v t - selfPairP b v t := by
    rw [← neg_sub, h₁, neg_neg]
  refine ⟨h₁, ?_, ?_⟩ <;> rw [h₂]
  · unfold selfLAGDual selfLAG
    module
  · unfold selfLAHDual selfLAH
    module

end HarmonicMap
