module

public import HarmonicMap.SixSphere.SelfEvenLift
public import HarmonicMap.SixSphere.SelfEvenGram
public import HarmonicMap.SixSphere.SelfEvenAffine
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two even moments and the radius error

III.2D.2, `main.tex` lines 11619–11653, (2D.3). Both projections
match the same moments. The radius error uses the component of the
constant perpendicular to the radius and its reciprocal.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- The weighted projection, its two moments, the energy split and (2D.3).
These identities apply without a parity assumption. -/
theorem self_even_projection (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    let m := ∫ t, f t ∂ν
    let b := 14 * ∫ t, q t * f t ∂ν
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) * b
    let Q := 6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2
    let Δ := ∫ t, s t * (f t - P t) ^ 2 ∂ν
    let M := 75 * Real.pi / 256
    let e := (∫ t, r t * f t ∂ν) - M * (m - b / 20)
    MemLp (fun t => r t * (f t - P t)) 2 ν ∧
    (∫ t, f t - P t ∂ν) = 0 ∧ (∫ t, q t * (f t - P t) ∂ν) = 0 ∧
    (∫ t, s t * P t ^ 2 ∂ν) = Q ∧ Δ = (∫ t, s t * f t ^ 2 ∂ν) - Q ∧
    e ^ 2 ≤ (1 - 59 / 50 * M ^ 2) * Δ ∧ (1 - 59 / 50 * M ^ 2) * Δ ≤ 0.0005 * Δ := by
  intro ν s r q m b P Q Δ M e
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  obtain ⟨cx, cy, _⟩ := self_even_radius a ha
  have cr : ContinuousOn r (Icc (-1) 1) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
  have cz : MemLp (fun t => r t * f t) 2 ν := self_gap_mem a ha (cr.mul hf)
  have cu : MemLp (fun _ => (1 : ℝ)) 2 ν := memLp_const _
  let x := cx.toLp _
  let y := cy.toLp _
  let z := cz.toLp _
  let u := cu.toLp _
  have hx : ⇑x =ᵐ[ν] r := cx.coeFn_toLp
  have hy : ⇑y =ᵐ[ν] fun t => (r t)⁻¹ := cy.coeFn_toLp
  have hz : ⇑z =ᵐ[ν] fun t => r t * f t := cz.coeFn_toLp
  have hu : ⇑u =ᵐ[ν] fun _ => 1 := cu.coeFn_toLp
  obtain ⟨hxx, hyy, hxy, hxz, hyz, huu, hux, huy, huz, hzz⟩ :=
    self_even_lift a ha f x y z u hx hy hz hu
  have hxz' : ⟪x, z⟫ = 6 * m / 7 - b / 14 := hxz.trans (self_even_affine a ha hf).1
  obtain ⟨h₁, h₂, hp, hv⟩ := self_even_gram x y z m b hxx hyy hxy hxz' hyz
  obtain ⟨hi, hm, hb, hP, hΔ⟩ := self_even_unlift a ha f m b x y z hx hy hz h₁ h₂
  have he := self_even_gram_error x y z u m b M hxx hyy hxy hxz' hyz huu hux huy
  let p := (m - 5 / 4 * b) • x + b • y
  have heq : Δ = ⟪z - p, z - p⟫ := hΔ
  have hΔ₀ : 0 ≤ Δ := by rw [heq]; exact real_inner_self_nonneg
  refine ⟨hi, hm, hb, hP.trans hp, hΔ.trans (hv.trans ?_), ?_,
    mul_le_mul_of_nonneg_right self_even_error_bound hΔ₀⟩
  · exact congrArg (· - Q) hzz
  · unfold e
    rw [heq, ← huz]
    exact he

end HarmonicMap
