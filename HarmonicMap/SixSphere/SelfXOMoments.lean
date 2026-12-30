module

public import HarmonicMap.SixSphere.SelfAngularWeak
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Moments of an arbitrary target coordinate of the angular mean

III.4D.1 and III.4D.3, (4D.2) of `main.tex`. The even profile has
the same constant and quadratic moments as the original profile.
The linear moment is the corresponding entry of the first harmonic.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem xo_even_test {ν : Measure ℝ}
    (hr : MeasurePreserving (fun z : ℝ => -z) ν ν) (F W : ℝ → ℝ)
    (he : ∀ t, W (-t) = W t) (hi : Integrable (fun t => W t * F t) ν) :
    (∫ t, W t * ((F t + F (-t)) / 2) ∂ν) = ∫ t, W t * F t ∂ν := by
  let g := fun t => W t * F t
  have hi' : Integrable (fun t => g (-t)) ν := hr.integrable_comp_of_integrable hi
  have hg : (∫ t, g (-t) ∂ν) = ∫ t, W t * F t ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g
  refine (self_pair_mean (H := fun t => W t * ((F t + F (-t)) / 2)) hi hi' rfl hg
    (ae_of_all _ fun t => ?_)).2
  unfold g
  rw [he]
  ring

/-- The zeroth, centered second and first moments in a target direction b. -/
theorem self_xo_moments {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (b : 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), b⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    let f := fun z => (F z + F (-z)) / 2
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    (∫ t, f t ∂ν) = ⟪sphereAverage u, b⟫ ∧
      14 * (∫ t, q t * f t ∂ν) = ⟪(14 : ℝ) • (∫ ξ : 𝕊, q ⟪(ξ : 𝔼), a⟫ • u ξ ∂μ), b⟫ ∧
      (∫ t, t * F t ∂ν) = ⟪firstHarmonic u a, b⟫ / 7 := by
  intro B a ν r X y F f q
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  obtain ⟨B', P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  have hB' : ⇑B' = B := funext hB
  rw [hB'] at hz
  have hX (z : ℝ) (η : 𝕋) : ⟪X z η, a⟫ = z := hz _ _
  have hw (W : ℝ → ℝ) (hc : Continuous W) :
      Integrable (fun t => W t * F t) ν ∧
      (∫ t, W t * F t ∂ν) = ⟪(∫ ξ : 𝕊, W ⟪(ξ : 𝔼), a⟫ • u ξ ∂μ), b⟫ := by
    have cw : Continuous fun ξ : 𝕊 => W ⟪(ξ : 𝔼), a⟫ • u ξ :=
      (hc.comp (continuous_subtype_val.inner continuous_const)).smul cu
    let G := fun ξ : 𝔼 => (⟪b, W ⟪ξ, a⟫ • u ξ⟫ : ℝ)
    obtain ⟨hi, hf⟩ := self_angular_fubini B' a h ha P hp G
      (integrable_sphere_of_continuous 6 _ (continuous_const.inner cw))
    rw [hB'] at hi hf
    have he : (fun t => W t * F t) = fun t => ∫ η, G (X t η) ∂σ := by
      funext t
      unfold F
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      dsimp only [G, y]
      rw [hX, real_inner_smul_right, real_inner_comm]
    rw [he, real_inner_comm, ← integral_inner (integrable_sphere_of_continuous 6 _ cw)]
    exact ⟨hi.integral_prod_left, hf.symm⟩
  have he (W : ℝ → ℝ) (hc : Continuous W) (hp : ∀ t, W (-t) = W t) :
      (∫ t, W t * f t ∂ν) = ⟪(∫ ξ : 𝕊, W ⟪(ξ : 𝔼), a⟫ • u ξ ∂μ), b⟫ := by
    obtain ⟨hi, hi'⟩ := hw W hc
    exact (xo_even_test (self_angular_reflect a) F W hp hi).trans hi'
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul, one_smul, sphereAverage] using
      he (fun _ => 1) continuous_const (fun _ => rfl)
  · rw [real_inner_smul_left]
    exact congrArg ((14 : ℝ) * ·) (he q ((continuous_id.pow 2).sub continuous_const)
      (fun t => by unfold q; rw [neg_sq]))
  · refine (hw (fun t => t) continuous_id).2.trans ?_
    rw [firstHarmonic_apply u cu a, finrank_euclideanSpace_fin, real_inner_smul_left]
    push_cast
    ring

end HarmonicMap
