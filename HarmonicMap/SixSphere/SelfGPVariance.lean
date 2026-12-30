module

public import HarmonicMap.SixSphere.SelfWRRegular
import HarmonicMap.Calculus.HomExt
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.Sphere.ParityParts
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular variance in the weak component

III.4A.5, `main.tex` lines 13976–13980. The even and odd parts of
the angular mean are orthogonal with weight t². Only the variance
within each angular slice loses that weight.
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
local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

private theorem gp_variance_slice {g : 𝕋 → ℝ} (hg : Continuous g)
    {t : ℝ} (ht : 0 < 1 - t ^ 2) :
    let m := ∫ η, g η ∂σ
    (∫ η, (t * g η) ^ 2 ∂σ) ≤ (t * m) ^ 2 + ∫ η, (g η - m) ^ 2 ∂σ := by
  intro m
  have hi := memLp_of_continuous_sphere hg
  have hv : (∫ η, (g η - m) ^ 2 ∂σ) = (∫ η, g η ^ 2 ∂σ) - m ^ 2 :=
    (ProbabilityTheory.variance_eq_integral hi.aemeasurable).symm.trans
      (ProbabilityTheory.variance_eq_sub hi)
  have hn : 0 ≤ (∫ η, g η ^ 2 ∂σ) - m ^ 2 := hv ▸ integral_nonneg fun _ => sq_nonneg _
  simp_rw [mul_pow]
  rw [integral_const_mul, hv]
  linarith only [mul_nonneg ht.le hn]

private theorem gp_variance_parity (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := fun t => (F t + F (-t)) / 2
    let O := fun t => (F t - F (-t)) / 2
    (∫ t, (t * F t) ^ 2 ∂ν) = (∫ t, (t * p t) ^ 2 ∂ν) + ∫ t, (t * O t) ^ 2 ∂ν := by
  intro ν p O
  have hr : ContinuousOn (fun t => F (-t)) (Icc (-1) 1) :=
    hF.comp continuousOn_id.neg fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hp : ContinuousOn p (Icc (-1) 1) := (hF.add hr).div_const 2
  have ho : ContinuousOn O (Icc (-1) 1) := (hF.sub hr).div_const 2
  have hi {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
      Integrable (fun t => (t * g t) ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_id.mul hg).pow 2)
  let H := fun t => (t * F t) ^ 2
  have hν : MeasurePreserving (fun t : ℝ => -t) ν ν := self_angular_reflect a
  have hi' : Integrable (fun t => H (-t)) ν := hν.integrable_comp_of_integrable (hi hF)
  have he : (∫ t, H (-t) ∂ν) = ∫ t, H t ∂ν :=
    hν.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding H
  rw [← integral_add (hi hp) (hi ho)]
  refine (self_pair_mean (H := fun t => (t * p t) ^ 2 + (t * O t) ^ 2)
    (hi hF) hi' rfl he (ae_of_all _ fun t => ?_)).2.symm
  dsimp only [p, O, H]
  ring

private theorem gp_variance_average (a : 𝔼) (ha : ‖a‖ = 1) {y : ℝ → 𝕋 → ℝ}
    (cy : ContinuousOn (Function.uncurry y) 𝕂)
    (hF : ContinuousOn (fun t => ∫ η, y t η ∂σ) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => ∫ η, y z η ∂σ
    let p := fun t => (F t + F (-t)) / 2
    let O := fun t => (F t - F (-t)) / 2
    (∫ t, (∫ η, (t * y t η) ^ 2 ∂σ) ∂ν) ≤
      (∫ t, (t * p t) ^ 2 ∂ν) + (∫ t, (t * O t) ^ 2 ∂ν) +
        ∫ t, (∫ η, (y t η - F t) ^ 2 ∂σ) ∂ν := by
  intro ν F p O
  have cF : ContinuousOn (fun q : ℝ × 𝕋 => F q.1) 𝕂 :=
    hF.comp continuous_fst.continuousOn fun _ hq => hq.1
  have iv : Integrable (fun t => ∫ η, (y t η - F t) ^ 2 ∂σ) ν :=
    (self_adjacent_integrable a ha ((cy.sub cF).pow 2)).integral_prod_left
  have iy : Integrable (fun t => ∫ η, (t * y t η) ^ 2 ∂σ) ν :=
    (self_adjacent_integrable a ha ((continuous_fst.continuousOn.mul cy).pow 2)).integral_prod_left
  have im : Integrable (fun t => (t * F t) ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_id.mul hF).pow 2)
  have hs : (∫ t, (t * F t) ^ 2 ∂ν) =
      (∫ t, (t * p t) ^ 2 ∂ν) + ∫ t, (t * O t) ^ 2 ∂ν := gp_variance_parity a ha hF
  rw [← hs, ← integral_add im iv]
  refine integral_mono_ae iy (im.add iv) ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
  have ct : Continuous (y t) :=
    cy.comp_continuous (continuous_const.prodMk continuous_id) (fun η => ⟨ht', mem_univ η⟩)
  exact gp_variance_slice ct ht

/-- The weak height moment is bounded by the two weighted means and the angular variance. -/
theorem self_gp_variance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    let p := fun t => (F t + F (-t)) / 2
    let O := fun t => (F t - F (-t)) / 2
    (∫ ξ, (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ^ 2 ∂μ) ≤
      (∫ t, (t * p t) ^ 2 ∂ν) + (∫ t, (t * O t) ^ 2 ∂ν) +
        ∫ t, (∫ η, (y t η - F t) ^ 2 ∂σ) ∂ν := by
  intro B a ν r X y F p O
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hF : ContinuousOn F (Icc (-1) 1) := (self_wr_regular hu e f).1
  obtain ⟨B', P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  have hB' : ⇑B' = B := funext hB
  rw [hB'] at hz
  have hX (t : ℝ) (η : 𝕋) : ⟪X t η, a⟫ = t := hz _ _
  have cy : ContinuousOn (Function.uncurry y) 𝕂 := by
    have hc := (self_adjacent_continuous hu B' a h ha).1
    rw [hB'] at hc
    exact hc.inner (𝕜 := ℝ) (continuousOn_const (c := f (Fin.last 6)))
  let G := fun ξ : 𝔼 => (⟪ξ, a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ^ 2
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cg : Continuous fun ξ : 𝕊 => G ξ :=
    ((continuous_subtype_val.inner continuous_const).mul (cu.inner continuous_const)).pow 2
  have eg := (self_angular_fubini B' a h ha P hp G (integrable_sphere_of_continuous 6 _ cg)).2
  rw [hB'] at eg
  refine Eq.trans_le (eg.trans ?_) (gp_variance_average a ha cy hF)
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (∫ η, G (X t η) ∂σ) = ∫ η, (t * y t η) ^ 2 ∂σ
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only [G, y]
  rw [hX]

end HarmonicMap
