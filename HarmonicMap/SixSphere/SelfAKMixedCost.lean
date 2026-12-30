module

public import HarmonicMap.SixSphere.SelfAKMixedPrice
import HarmonicMap.SixSphere.SelfAKCenter
import HarmonicMap.SixSphere.SelfAKResidual
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Removing the radial multiples in the mixed cost

III.5A.3 of `main.tex`. The remainder pairs to zero against every
constant matrix times the radius, so both radial errors in (AK2)
can replace their original coefficients under the integral.
-/

open MeasureTheory Metric Matrix Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The mixed cost for the radially even matrix and its orthogonal remainder. -/
theorem self_ak_mixed_cost (a : 𝔼) (ha : ‖a‖ = 1) (v M : 𝕄) (hv : vᵀ = v)
    (hz : v.trace = 0) (hM : M = (Real.sqrt 24 / 4) • ((54 : ℝ) • v))
    {p h₀ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 54 * ‖v‖ ≤ 7.114 * p)
    (hh : 0 ≤ h₀) (hh' : h₀ ≤ 0.021) {R : ℝ → 𝕄} (hR : ContinuousOn R (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let x := fun t => 1 - r t ^ 2
    let k := fun t => 1 + 0.10 * x t
    let lam := fun t => 5.1 * k t ^ 2 - 4.5 * 0.68 * k t
    let D := fun t => r t * (39.6812 - 9.8865 * x t)
    let V₀ := fun t => 30.15375 * r t ^ 2 - 3.2385 * r t ^ 4 - 0.14025 * r t ^ 6
    let V := fun t => -6 * lam t - D t + 0.75 * V₀ t
    let w := (0.005 - 0.0025 * 54 * h₀) • v +
      (0.002 : ℝ) • (v * M - ((v * M).trace / 6) • (1 : 𝕄))
    let F := fun z => (V z + 0.0965 * V₀ z) * (v * (R z)ᵀ).trace +
      V₀ z * (w * (R z)ᵀ).trace
    (∀ A : 𝕄, (∫ z, r z * (A * (R z)ᵀ).trace ∂ρ) = 0) →
    Integrable F ρ ∧
      -(0.88 * ‖v‖ ^ 2 + 6.70 * (∫ z, ‖R z‖ ^ 2 ∂ρ)) ≤ 2 * (∫ z, F z ∂ρ) := by
  intro ρ r x k lam D V₀ V w F ho
  let f := fun z => V z + 0.0965 * V₀ z + 31 * r z
  let g := fun z => V₀ z - 26.775 * r z
  let G := fun z => f z * (v * (R z)ᵀ).trace + g z * (w * (R z)ᵀ).trace
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have c₀ : Continuous V₀ := by unfold V₀; fun_prop
  have cV : Continuous V := by unfold V lam k D x; fun_prop
  have cf : ContinuousOn f (Icc (-1) 1) := by unfold f; fun_prop
  have cg : ContinuousOn g (Icc (-1) 1) := by unfold g; fun_prop
  have hw := self_ak_center_mixed v M hv hz hM hp hp' hk hh hh'
  obtain ⟨hf, hg⟩ := self_ak_residual a ha
  obtain ⟨iG, hG⟩ := self_ak_mixed_price a ha v w cf cg hR hw hf.le hg
  have ir (A : 𝕄) : Integrable (fun z => r z * (A * (R z)ᵀ).trace) ρ := by
    have hc : Continuous (fun p : 𝕄 × 𝕄 => (p.1 * p.2ᵀ).trace) :=
      (continuous_fst.matrix_mul continuous_snd.matrix_transpose).matrix_trace
    have cA : ContinuousOn (fun _ : ℝ => A) (Icc (-1) 1) := continuousOn_const
    exact self_pair_integrable a ha (cr.continuousOn.mul (hc.comp_continuousOn (cA.prodMk hR)))
  have he : F = fun z => G z - 31 * (r z * (v * (R z)ᵀ).trace) +
      26.775 * (r z * (w * (R z)ᵀ).trace) := by
    funext z
    unfold F G f g
    ring
  have i₁ := (ir v).const_mul (31 : ℝ)
  have i₂ := (ir w).const_mul (26.775 : ℝ)
  rw [he]
  refine ⟨(iG.sub' i₁).add i₂, ?_⟩
  rw [integral_add (iG.sub' i₁) i₂, integral_sub iG i₁, integral_const_mul,
    integral_const_mul, ho v, ho w, mul_zero, mul_zero, sub_zero, add_zero]
  exact hG

end HarmonicMap
