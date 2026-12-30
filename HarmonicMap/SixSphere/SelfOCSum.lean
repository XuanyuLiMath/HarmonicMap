module

public import HarmonicMap.SixSphere.SelfOCHeight
public import HarmonicMap.Defs.SelfMode
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The radial excess summed over strong coordinates

III.5D.2 of `main.tex`. Apply the odd ground-state identity to
each angular L² coefficient and sum over the six target coordinates.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

local notation "𝓑" => (Fin 6 → 𝓛)

/-- Completing the degree-two derivative before applying (OC1). -/
theorem self_oc_sum (a : 𝔼) (ha : ‖a‖ = 1) {B X : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (hx : ContinuousOn X (Icc (-1) 1))
    (h₀ : B 0 = 0)
    (hd : ∀ z ∈ Ioo (-1) 1, HasDerivAt B ((1 - z ^ 2)⁻¹ • X z) z) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let R := fun t => X t - (1 / t) • B t + (3 * t) • B t
    let L := fun t => (∑ k, ‖R t k‖ ^ 2) / s t
    let F := fun t => ((∑ k, ‖X t k‖ ^ 2) + (12 - 24 * s t) * (∑ k, ‖B t k‖ ^ 2)) / s t
    Integrable F ν ∧ Integrable L ν ∧ (∫ t, L t ∂ν) = ∫ t, F t ∂ν := by
  intro ν s R L F
  let H := fun k t => (‖X t k‖ ^ 2 + (12 - 24 * s t) * ‖B t k‖ ^ 2) / s t
  let G := fun k t => ‖R t k‖ ^ 2 / s t
  have hi (k : Fin 6) : Integrable (H k) ν ∧ Integrable (G k) ν ∧
      (∫ t, G k t ∂ν) = ∫ t, H k t ∂ν := by
    refine self_oc_height a ha (continuousOn_pi.mp hb k) (continuousOn_pi.mp hx k)
      (congrFun h₀ k) ?_
    exact fun t ht => hasDerivAt_pi.mp (hd t ht) k
  have hf : F = fun t => ∑ k, H k t := by
    funext t
    simp only [F, H, ← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
  have hl : L = fun t => ∑ k, G k t := by
    funext t
    simp only [L, G, Finset.sum_div]
  rw [hf, hl]
  refine ⟨integrable_finsetSum _ fun k _ => (hi k).1,
    integrable_finsetSum _ fun k _ => (hi k).2.1, ?_⟩
  rw [integral_finsetSum _ fun k _ => (hi k).2.1, integral_finsetSum _ fun k _ => (hi k).1]
  exact Finset.sum_congr rfl fun k _ => (hi k).2.2

end HarmonicMap
