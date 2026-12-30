module

public import HarmonicMap.Defs.SelfWHLower
public import HarmonicMap.SixSphere.SelfWDFeeIntegral
import Mathlib.Tactic.Ring

/-!
# The integrated degree-one coefficients

III.4F.4, (4F.1) of `main.tex`, lines 15906–15936. Adding back
the two fees leaves the even potential and constant multiples of
the two parity masses.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Separate the integrable fees from the remaining coefficients in (4F.1). -/
theorem self_wh_fees (n : 𝔼) (hn : ‖n‖ = 1) (a t : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {X Y : ℝ → ℝ} (hx : ContinuousOn X (Icc (-1) 1)) (hy : ContinuousOn Y (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let H := fun z => selfWHOnePhi (1 - z ^ 2) * X z
    let F := fun z => selfWDHO (z ^ 2) s * X z + selfWDHE (z ^ 2) * Y z
    let C := fun z => (22.875 + (selfWHOnePhi (1 - z ^ 2) - 28.65) + 3.65 * s -
      selfWDHO (z ^ 2) s + 5.23 * s + 8.88 * (a - s)) * X z +
      (40.225 + 6 * s - selfWDHE (z ^ 2) + 12 * t - 14 * s) * Y z
    Integrable H ν → Integrable F ν ∧ Integrable C ν ∧
      (∫ z, F z ∂ν) + (∫ z, C z ∂ν) = (∫ z, H z ∂ν) +
        (22.875 - 28.65 + 3.65 * s + 5.23 * s + 8.88 * (a - s)) * (∫ z, X z ∂ν) +
        (40.225 + 6 * s + 12 * t - 14 * s) * (∫ z, Y z ∂ν) := by
  intro ν H F C ih
  let A := 22.875 - 28.65 + 3.65 * s + 5.23 * s + 8.88 * (a - s)
  let B := 40.225 + 6 * s + 12 * t - 14 * s
  obtain ⟨io, ie⟩ := self_wd_fee_integral n hn hs hx hy
  have hf : Integrable F ν := io.add ie
  have ia := (self_pair_integrable n hn hx).const_mul A
  have ib := (self_pair_integrable n hn hy).const_mul B
  have h₁ : Integrable (fun z => H z + A * X z) ν := ih.add ia
  have h₂ : Integrable (fun z => H z + A * X z + B * Y z) ν := h₁.add ib
  have hc : C = fun z => H z + A * X z + B * Y z - F z := by
    funext z
    unfold C H F A B
    ring
  rw [hc]
  refine ⟨hf, h₂.sub hf, ?_⟩
  rw [integral_sub h₂ hf, integral_add h₁ ib, integral_add ih ia,
    integral_const_mul, integral_const_mul, add_comm, sub_add_cancel]

end HarmonicMap
