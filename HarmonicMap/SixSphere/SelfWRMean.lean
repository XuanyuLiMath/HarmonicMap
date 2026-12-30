module

public import HarmonicMap.SixSphere.SelfAngularWeak
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# Moments of the weak angular average

III.2A.1 and III.4A.1, `main.tex` lines 13618–13643. The first
moment is fixed by the matched frame. The constant and centered
quadratic tests are even, so either sees only the even profile.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem wr_even_weight {ν : Measure ℝ}
    (hr : MeasurePreserving (fun t : ℝ => -t) ν ν) (F W : ℝ → ℝ)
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

/-- The three low moments of the weak radial profile in the matched target frame. -/
theorem self_wr_mean {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    let p := fun z => (F z + F (-z)) / 2
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    ContinuousOn F (Icc (-1) 1) →
      (∫ t, t * F t ∂ν) = α (Fin.last 6) / 7 ∧
      (∫ t, p t ∂ν) = ⟪sphereAverage u, f (Fin.last 6)⟫ ∧
      14 * (∫ t, (t ^ 2 - 1 / 7) * p t ∂ν) = ⟪b, f (Fin.last 6)⟫ := by
  intro B a ν r X y F p b hF
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  have hB' : ⇑B' = B := funext hB
  rw [hB'] at hz
  have hX (z : ℝ) (η : 𝕋) : ⟪X z η, a⟫ = z := hz _ _
  have hw (W : ℝ → ℝ) (hc : Continuous W) (he : ∀ t, W (-t) = W t) :
      (∫ t, W t * p t ∂ν) = ⟪(∫ ξ : 𝕊, W ⟪(ξ : 𝔼), a⟫ • u ξ ∂μ), f (Fin.last 6)⟫ := by
    have hi : Integrable (fun t => W t * F t) ν :=
      self_pair_integrable a ha (hc.continuousOn.mul hF)
    refine (wr_even_weight (self_angular_reflect a) F W he hi).trans ?_
    have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
    have cw : Continuous fun ξ : 𝕊 => W ⟪(ξ : 𝔼), a⟫ • u ξ :=
      (hc.comp (continuous_subtype_val.inner continuous_const)).smul cu
    have iw := integrable_sphere_of_continuous 6 _ cw
    rw [real_inner_comm, ← integral_inner iw]
    have hf := (self_angular_fubini B' a h ha P hp
      (fun ξ => ⟪f (Fin.last 6), W ⟪ξ, a⟫ • u ξ⟫)
      (integrable_sphere_of_continuous 6 _ (continuous_const.inner cw))).2
    rw [hB'] at hf
    refine Eq.trans ?_ hf.symm
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change W t * (∫ η, y t η ∂σ) =
      ∫ η, ⟪f (Fin.last 6), W ⟪X t η, a⟫ • u (X t η)⟫ ∂σ
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only [y]
    rw [hX, real_inner_smul_right, real_inner_comm]
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans ?_ (self_angular_weak hu hA).2
    exact integral_congr_ae (ae_of_all _ fun t => (integral_const_mul t (y t)).symm)
  · simpa only [one_mul, one_smul, sphereAverage] using
      hw (fun _ => 1) continuous_const (fun _ => rfl)
  · unfold b
    rw [real_inner_smul_left]
    exact congrArg ((14 : ℝ) * ·) (hw (fun t => t ^ 2 - 1 / 7)
      ((continuous_id.pow 2).sub continuous_const) (fun t => by rw [neg_sq]))

end HarmonicMap
