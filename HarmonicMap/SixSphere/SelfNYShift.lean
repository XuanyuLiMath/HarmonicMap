module

public import HarmonicMap.Defs.SelfNU
public import HarmonicMap.SixSphere.SelfNYMatrix
public import HarmonicMap.SixSphere.SelfNYRate
public import HarmonicMap.SixSphere.SelfMQTail
public import HarmonicMap.SixSphere.SelfNVTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two residual prices in (FI21) and (FI23)

III.7D.1–2 of `main.tex`. Apply the two different
constant corrections before estimating the norms. The signed
profiles already include their first shift.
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

/-- The complete shifted tail for the trace. -/
theorem self_ny_trace_tail (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) {g t u h : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hu' : u ≤ 5 * t) (hh : 0 ≤ h) (hh' : h ≤ 0.0203) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMOTail ν (fun r => F r - 2 * u * h) ≤ (0.187 * g) ^ 2 →
    selfMOTail ν (fun r => F r + 100.8 * t * (1 - h)) ≤ (1.448 * t + 0.187 * g) ^ 2 := by
  intro ν hF
  have e (r : ℝ) : F r + 100.8 * t * (1 - h) =
      F r - 2 * u * h + (100.8 * t * (1 - h) + 2 * u * h) := by ring
  simp_rw [e]
  rw [add_comm (1.448 * t)]
  exact self_ny_tail a ha (hf.sub continuousOn_const) (by positivity) (by positivity) _ hF
    (self_ny_rate_h (self_mq_tail a ha).2.2.le ht hu hu' hh hh')

/-- The complete shifted tail of the symmetric source, summed over every entry. -/
theorem self_ny_sym_tail (a : 𝔼) (ha : ‖a‖ = 1) {G : ℝ → 𝕄}
    (hg : ∀ i j, ContinuousOn (fun r => G r i j) (Icc (-1) 1)) (S : 𝕄)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 5 * t)
    {b v : 𝔽} {R₃ R₅ : 𝕄} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    selfNUResult ν (fun r => G r + (2 * u) • S) R₃ R₅ (selfNUQuad 7.7 7.9 2.2 ‖b‖ ‖v‖) →
    (∑ i, ∑ j, selfMOTail ν (fun r => G r i j + 100.8 * t * S i j)) ≤
      (0.393 * g + 0.191 * p * t) ^ 2 := by
  intro ν p g hG
  have h₀ : 0 ≤ p := by dsimp only [p]; positivity
  have h₁ : 0 ≤ g := by dsimp only [g]; positivity
  have e (i j : Fin 6) (r : ℝ) : G r i j + 100.8 * t * S i j =
      (G r + (2 * u) • S) i j + ((100.8 * t - 2 * u) • S) i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp_rw [e]
  refine self_ny_matrix a ha (G := fun r => G r + (2 * u) • S)
    (fun i j => (hg i j).add continuousOn_const) (by positivity) (by positivity) _ ?_ ?_
  · exact hG.2.trans (pow_le_pow_left₀ (by unfold selfNUQuad; positivity)
      (self_nv_tails ‖b‖ ‖v‖).1 2)
  · exact self_ny_rate_r (self_mq_tail a ha).2.2.le ht hu hu' S

end HarmonicMap
