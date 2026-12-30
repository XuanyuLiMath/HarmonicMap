module

public import HarmonicMap.SixSphere.SelfHBContinuous
public import HarmonicMap.SixSphere.SelfHBGapModes
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.NormNum

/-!
# Integrability of the adjusted quadratic

III.5D.1 of `main.tex`. The divided difference supplies continuous
data through zero. Use the explicit division only almost
everywhere in the height measure.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The odd (HB) integrand with the residual derivative from (2D.1). -/
theorem self_hb_adjusted (a : 𝔼) (ha : ‖a‖ = 1) (p : ℝ) {f D : ℝ → 𝓑}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let R := fun t => D t - (1 / t) • f t
    Integrable (fun t => selfHBForm true p (r t) (f t) (R t)) ν := by
  intro ν r R
  have cq : ContinuousOn (dslope f 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨hf, (hd 0 (by norm_num)).differentiableAt⟩
  refine (self_pair_integrable a ha (self_hb_continuous true p hf (hD.sub cq))).congr ?_
  filter_upwards [self_pair_ae a ha] with t ht
  change selfHBForm true p (r t) (f t) (D t - dslope f 0 t) = _
  unfold R
  rw [dslope_of_ne f ht, slope_def_module, h₀, sub_zero, sub_zero, one_div]

end HarmonicMap
