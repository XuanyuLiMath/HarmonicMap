module

public import HarmonicMap.SixSphere.SelfAdjacentContinuous
public import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.Calculus.HomExt
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed quadratic moments of the odd first-mode matrix

III.5F.3 of `main.tex`. In the average of the two heights the position
terms cancel. The remaining angular moment gives one target coordinate
of the vector moment in (G18).
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem os_vector_slices (a : 𝔼) (ha : ‖a‖ = 1) (i j : Fin 6)
    (p : ℝ → 𝕋 → ℝ) (hp : ContinuousOn p.uncurry (Icc (-1) 1 ×ˢ univ)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let A := fun t => 6 * ∫ η, (p t η - (η : 𝔽) i) * (η : 𝔽) j ∂σ
    (∫ t, t * r t * (1 / 2 * (A t - A (-t))) ∂ν) =
      6 * ∫ t, t * r t * (∫ η, p t η * (η : 𝔽) j ∂σ) ∂ν := by
  intro ν r A
  let H := fun t => ∫ η, p t η * (η : 𝔽) j ∂σ
  let G := fun t => t * r t * H t
  let C := ∫ η : 𝕋, (η : 𝔽) i * (η : 𝔽) j ∂σ
  have cc (k : Fin 6) : Continuous (fun η : 𝕋 => (η : 𝔽) k) :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  have hA (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : A t = 6 * (H t - C) := by
    have hi := integrable_sphere_of_continuous 5 _ ((self_aw_slice hp ht).mul (cc j))
    have hj := integrable_sphere_of_continuous 5 _ ((cc i).mul (cc j))
    unfold A H C
    simp_rw [sub_mul]
    exact congrArg (fun v : ℝ => 6 * v) (integral_sub hi hj)
  have cH : ContinuousOn H (Icc (-1) 1) :=
    self_aw_mean (g := fun t η => p t η * (η : 𝔽) j)
      (hp.mul ((cc j).comp continuous_snd).continuousOn)
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have iG : Integrable G ν :=
    self_pair_integrable a ha ((continuousOn_id.mul cr.continuousOn).mul cH)
  have h := self_angular_reflect a
  have iN : Integrable (fun t => G (-t)) ν := h.integrable_comp_of_integrable iG
  have hN : (∫ t, G (-t) ∂ν) = ∫ t, G t ∂ν :=
    h.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding G
  have he : (fun t => t * r t * (1 / 2 * (A t - A (-t)))) =ᵐ[ν]
      fun t => 3 * (G t + G (-t)) := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
    have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht'.2, neg_le.mp ht'.1⟩
    rw [hA t ht', hA (-t) hn]
    simp only [G, r, neg_sq]
    ring
  change _ = 6 * ∫ t, G t ∂ν
  rw [integral_congr_ae he, integral_const_mul, integral_add iG iN, hN]
  ring

/-- Each weighted entry of the odd displacement is six times a mixed moment of the link. -/
theorem self_os_vector_entry {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (i j : Fin 6) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let m := fun j : Fin 6 => ∫ ξ : 𝕊, (⟪(ξ : 𝔼), e j.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) • u ξ ∂μ
    (∫ t, t * r t * O t i j ∂ν) = 6 * ⟪m j, f i.castSucc⟫ := by
  intro ι a r Z A₀ O ν m
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B, P, hB, h, hc, hp, hi, hz, -⟩ := self_angular_coordinates e
  have hb : ⇑B = ι := funext hB
  let p := fun t (η : 𝕋) => (⟪u (Z t η), f i.castSucc⟫ : ℝ)
  have cp : ContinuousOn p.uncurry (Icc (-1) 1 ×ˢ univ) := by
    have cu := (self_adjacent_continuous hu B a h ha).1
    rw [hb] at cu
    exact cu.inner (𝕜 := ℝ) (continuousOn_const (c := f i.castSucc))
  refine (os_vector_slices a ha i j p cp).trans (congrArg (fun v : ℝ => 6 * v) ?_)
  let g := fun ξ : 𝔼 => (⟪ξ, e j.castSucc⟫ * ⟪ξ, a⟫ : ℝ) • u ξ
  have cg : Continuous (fun ξ : 𝕊 => g ξ) :=
    ((continuous_subtype_val.inner (𝕜 := ℝ) continuous_const).mul
      (continuous_subtype_val.inner (𝕜 := ℝ) continuous_const)).smul
        (continuous_sphere_restrict hu.contDiffOn.continuousOn)
  have ig := integrable_sphere_of_continuous 6 _ cg
  have hf := (self_angular_fubini B a h ha P hp (fun ξ => ⟪f i.castSucc, g ξ⟫)
    (integrable_sphere_of_continuous 6 _ (continuous_const.inner cg))).2
  rw [hb] at hf
  change _ = ⟪∫ ξ : 𝕊, g ξ ∂μ, f i.castSucc⟫
  rw [real_inner_comm, ← integral_inner ig, hf]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he : ⟪Z t η, e j.castSucc⟫ = r t * (η : 𝔽) j := by
    rw [← hc]
    unfold Z a
    rw [← hb, hi]
    rfl
  have ht : ⟪Z t η, a⟫ = t := by
    unfold Z
    rw [← hb]
    exact hz _ _
  change t * r t * (p t η * (η : 𝔽) j) = ⟪f i.castSucc, g (Z t η)⟫
  unfold g p
  rw [real_inner_smul_right, he, ht, real_inner_comm (f i.castSucc)]
  ring

end HarmonicMap
