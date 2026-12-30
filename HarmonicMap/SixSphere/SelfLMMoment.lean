module

public import HarmonicMap.SixSphere.SelfLMSplit
public import HarmonicMap.SixSphere.SelfLHMem
import HarmonicMap.SixSphere.SelfLMMaps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Angular decomposition of the quadratic radius moment

III.6B.2 of `main.tex`, (EV5). The three angular projections commute
with the radial integral. The moment thus satisfies the same mass
identity as an angular field at fixed height.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Splitting the degree-two correction in (EV3) across the columns of (EV5). -/
theorem self_lm_moment (a : 𝔼) (ha : ‖a‖ = 1) {B : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (hm : ∀ t k, B t k ∈ sphericalHarmonic 5 2) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∑ i, ‖selfLHQ ν (fun t => B t i)‖ ^ 2) =
      ‖selfLHQ ν (fun t => selfLBUpper (B t))‖ ^ 2 +
      ‖selfLHQ ν (fun t => selfLBLower (B t))‖ ^ 2 +
      ∑ i, ‖selfLHQ ν (fun t => selfLMTangent (B t) i)‖ ^ 2 := by
  intro ν
  have cr : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hi : Integrable (fun t => (selfZonal 2 t * Real.sqrt (1 - t ^ 2)) • B t) ν :=
    self_xo_integrable a ha (((self_zonal_continuous 2).mul cr).continuousOn.smul hb)
  have hc (P : 𝓑 →L[ℝ] 𝓛) : P (selfLHQ ν B) = selfLHQ ν (fun t => P (B t)) := by
    unfold selfLHQ
    rw [← P.integral_comp_comm hi]
    simp only [map_smul]
  have hp (i : Fin 6) : selfLHQ ν B i = selfLHQ ν (fun t => B t i) :=
    hc (ContinuousLinearMap.proj i)
  have hv (i : Fin 6) : selfLHQ ν B i ∈ sphericalHarmonic 5 2 := by
    rw [hp]
    exact (self_lh_mem (sphericalHarmonic 5 2) a ha (continuousOn_pi.mp hb i)
      (fun t => hm t i)).2
  obtain ⟨Y, A, N, hY, hA, hN⟩ := self_lm_maps
  have hy := hc Y
  have hu := hc A
  have hn (i : Fin 6) := hc (N i)
  simp only [hY] at hy
  simp only [hA] at hu
  simp only [hN] at hn
  simpa only [hp, hu, hy, hn] using (self_lm_split hv).2.2.2

end HarmonicMap
