module

public import HarmonicMap.SixSphere.SelfLOBessel
public import HarmonicMap.SixSphere.SelfLMMaps
public import HarmonicMap.SixSphere.SelfLMSplit
public import HarmonicMap.Defs.SelfLO

/-!
# High masses in the three angular columns

III.7B.1 of `main.tex`. The coefficient error is paid from
the two low modes. Each of the remaining masses is a
nonnegative quantity by Bessel's inequality.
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

/-- The high masses used to compare (EV5) with (FI1) are nonnegative. -/
theorem self_lp_high (a : 𝔼) (ha : ‖a‖ = 1) {B : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (hm : ∀ t i, B t i ∈ sphericalHarmonic 5 2) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    0 ≤ selfLOHigh ν (fun t => selfLBLower (B t)) ∧
    0 ≤ selfLOHigh ν (fun t => selfLBUpper (B t)) ∧
    ∀ i, 0 ≤ selfLOHigh ν (fun t => selfLMTangent (B t) i) := by
  intro ν
  have hh {J : ℕ} (P : 𝓑 → 𝓛) (Q : 𝓑 →L[ℝ] 𝓛) (hQ : ∀ y, Q y = P y)
      (h : ∀ t, P (B t) ∈ sphericalHarmonic 5 J) :
      0 ≤ selfLOHigh ν (fun t => P (B t)) := by
    have hc : ContinuousOn (fun t => P (B t)) (Icc (-1) 1) := by
      simp_rw [← hQ]
      exact Q.continuous.comp_continuousOn hb
    exact sub_nonneg.mpr (self_lo_bessel (sphericalHarmonic 5 J) a ha hc h)
  obtain ⟨Y, A, N, hY, hA, hN⟩ := self_lm_maps
  exact ⟨hh selfLBLower Y hY (fun t => (self_lm_split (hm t)).1),
    hh selfLBUpper A hA (fun t => (self_lm_split (hm t)).2.1),
    fun i => hh (fun y => selfLMTangent y i) (N i) (hN i)
      (fun t => (self_lm_split (hm t)).2.2.1 i)⟩

end HarmonicMap
