module

public import HarmonicMap.SixSphere.SelfNYExpand
public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.Defs.SelfNU
import Mathlib.Tactic.Ring

/-!
# The three symmetric costs before estimation

III.7D.2 of `main.tex`. Subtract the constant
correction from the two signed coefficients, then sum all
coordinates of (FL3) with the Frobenius norm.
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

/-- The symmetric cost in terms of the two projections of the shifted source. -/
theorem self_nz_expand (a : 𝔼) (ha : ‖a‖ = 1) {G : ℝ → 𝕄}
    (hg : ∀ i j, ContinuousOn (fun z => G z i j) (Icc (-1) 1))
    (t u : ℝ) (S C : 𝕄) {R₃ R₅ : 𝕄} {c : ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Z := selfNYZ t
    selfNUResult ν (fun z => G z + (2 * u) • S) R₃ R₅ c →
    -(∑ i, ∑ j, selfMPResult ν 0.885 Z t (S i j) (C i j) (fun z => G z i j)) =
      ‖selfNYFirst t u R₃ R₅ S C‖ ^ 2 / (4 * selfNYQ 0.885 Z t) +
      ‖R₅ + (selfMPFive * (37.6 * t - 2 * u)) • S‖ ^ 2 / (4 * selfNYD 0.885 Z t) +
      (∑ i, ∑ j, selfMOTail ν (fun r => G r i j + 100.8 * t * S i j)) /
        (4 * (Z + 38.72 * t)) - selfNYGain ν t * ‖S‖ ^ 2 := by
  intro ν Z h
  simp only [self_ak_frobenius, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hx, hy⟩ := h.1 i j
  rw [self_ny_expand a ha (hg i j) 0.885 Z t (S i j) (C i j) (2 * u * S i j)
    (x := R₃ i j) (y := R₅ i j) hx hy]
  simp only [selfNYFirst, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Z]
  ring

end HarmonicMap
