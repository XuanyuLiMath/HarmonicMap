module

public import HarmonicMap.SixSphere.SelfEvenRadius
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.Defs.SelfMode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Integrability at the two poles

III.5G.1 of `main.tex`. Only the measurable factor 1/s is singular.
The linear and quadratic profiles extend continuously to the poles.
-/

open MeasureTheory Metric Finset Set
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

/-- A continuous factor times an affine function of the inverse squared radius. -/
theorem self_ec_radial (a : 𝔼) (ha : ‖a‖ = 1) (c d : ℝ)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => (c / (1 - t ^ 2) + d) * F t) ν := by
  intro ν
  obtain ⟨_, hy, _, _, _, _, hr⟩ := self_even_radius a ha
  have hf := self_pair_integrable a ha hF
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hi := hy.integrable_sq.bdd_mul (c := C) hf.aestronglyMeasurable
    ((self_angular_poles a ha).1.mono fun t ht => hC t ⟨by nlinarith, by nlinarith⟩)
  refine ((hi.const_mul c).add (hf.const_mul d)).congr ?_
  filter_upwards [hr] with t ht
  change c * (F t * (Real.sqrt (1 - t ^ 2))⁻¹ ^ 2) + d * F t = _
  rw [inv_pow, ht.1]
  ring

/-- The whole quadratic loss, with the lowering coefficient kept separate. -/
theorem self_ec_quadratic (a : 𝔼) (ha : ‖a‖ = 1) (g : ℝ)
    {B T : ℝ → 𝓑} (hb : ContinuousOn B (Icc (-1) 1)) (ht : ContinuousOn T (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let L := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B t k))
    let A := fun t => 0.30 * (∑ k, ‖T t k‖ ^ 2) +
      3.1 * ((∑ k, ‖B t k‖ ^ 2) - 0.5 * ‖L t‖ ^ 2)
    Integrable (fun t => (1.60 * g / (1 - t ^ 2) + 0.80) * A t) ν := by
  intro ν L A
  have cL : ContinuousOn L (Icc (-1) 1) := by
    have cu : ContinuousOn (fun t => ∑ k, degreeStep 5 1 k (B t k)) (Icc (-1) 1) :=
      continuousOn_finsetSum _ fun k _ =>
        (degreeStep 5 1 k).continuous.comp_continuousOn (continuousOn_pi.mp hb k)
    exact cu.const_smul (selfModeV 2)⁻¹
  have h (x : ℝ → 𝓑) (hx : ContinuousOn x (Icc (-1) 1)) :
      ContinuousOn (fun t => ∑ k, ‖x t k‖ ^ 2) (Icc (-1) 1) :=
    continuousOn_finsetSum _ fun k _ => (continuousOn_pi.mp hx k).norm.pow 2
  have ca : ContinuousOn A (Icc (-1) 1) :=
    (continuousOn_const.mul (h T ht)).add
      (continuousOn_const.mul ((h B hb).sub (continuousOn_const.mul (cL.norm.pow 2))))
  exact self_ec_radial a ha (1.60 * g) 0.80 ca

end HarmonicMap
