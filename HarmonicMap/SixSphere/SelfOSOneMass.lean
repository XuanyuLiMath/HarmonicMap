module

public import HarmonicMap.Defs.SelfWS
public import HarmonicMap.SixSphere.SelfOCFourMass
import HarmonicMap.SixSphere.SelfAKLinkMatrix
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting the strong first angular mass

III.4G.4 of `main.tex`. The angular moment matrix represents the full
first harmonic. Reflection preserves its integrated mass, so the odd and
even matrices contribute independently.
-/

open MeasureTheory Metric Set Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_one_split (M D : 𝕄) :
    2 * (‖(1 / 2 : ℝ) • (M - D)‖ ^ 2 / 6 + ‖(1 / 2 : ℝ) • (M + D)‖ ^ 2 / 6) =
      ‖M‖ ^ 2 / 6 + ‖D‖ ^ 2 / 6 := by
  have he : ‖M - D‖ ^ 2 + ‖M + D‖ ^ 2 = 2 * ‖M‖ ^ 2 + 2 * ‖D‖ ^ 2 := by
    simp only [self_ak_frobenius, Matrix.add_apply, Matrix.sub_apply, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linarith only [he]

private theorem os_one_reflect (a : 𝔼) (ha : ‖a‖ = 1) {M : ℝ → 𝕄}
    (cm : ContinuousOn M (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let O := fun t => (1 / 2 : ℝ) • (M t - M (-t))
    let A := fun t => (1 / 2 : ℝ) • (M t + M (-t))
    (∫ t, ‖M t‖ ^ 2 / 6 ∂ν) = (∫ t, ‖O t‖ ^ 2 / 6 ∂ν) + ∫ t, ‖A t‖ ^ 2 / 6 ∂ν := by
  intro ν O A
  let F := fun t => ‖M t‖ ^ 2 / 6
  let H := fun t => ‖O t‖ ^ 2 / 6 + ‖A t‖ ^ 2 / 6
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cr : ContinuousOn (fun t => M (-t)) (Icc (-1 : ℝ) 1) := cm.comp continuousOn_id.neg hn
  have co : ContinuousOn O (Icc (-1) 1) := (cm.sub cr).const_smul (1 / 2 : ℝ)
  have ca : ContinuousOn A (Icc (-1) 1) := (cm.add cr).const_smul (1 / 2 : ℝ)
  have io : Integrable (fun t => ‖O t‖ ^ 2 / 6) ν :=
    self_pair_integrable a ha ((co.norm.pow 2).div_const 6)
  have ia : Integrable (fun t => ‖A t‖ ^ 2 / 6) ν :=
    self_pair_integrable a ha ((ca.norm.pow 2).div_const 6)
  have hf : Integrable F ν := self_pair_integrable a ha ((cm.norm.pow 2).div_const 6)
  have hr := self_angular_reflect a
  have hi : Integrable (fun t => F (-t)) ν := hr.integrable_comp_of_integrable hf
  have h : (∫ t, F (-t) ∂ν) = ∫ t, F t ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding F
  rw [← integral_add io ia]
  exact (self_pair_mean (H := H) hf hi rfl h
    (Filter.Eventually.of_forall fun t => os_one_split (M t) (M (-t)))).2.symm

/-- The odd and even first angular moments account for all of the strong degree-one mass. -/
theorem self_os_one_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfWSOneMass u e f = (∫ t, ‖O t‖ ^ 2 / 6 ∂ν) + ∫ t, ‖A t‖ ^ 2 / 6 ∂ν := by
  intro ι a r Z A₀ O A ν
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B, hB, hb, -⟩ := self_angular_frame e
  have hm := (self_ak_link_matrix hu B a hb ha (fun i => f i.castSucc)).1
  rw [show ⇑B = ι from funext hB] at hm
  have cm : ContinuousOn A₀ (Icc (-1) 1) := hm
  refine Eq.trans ?_ (os_one_reflect a ha cm)
  let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
    (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
  let V := fun t k => harmonicProj 5 1 (fun η : 𝕋 => q t η k)
  change (∫ t, ∑ k, ‖V t k‖ ^ 2 ∂ν) = ∫ t, ‖A₀ t‖ ^ 2 / 6 ∂ν
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have hz : t ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
  have cq : Continuous fun η : 𝕋 => q t η :=
    (self_aw_slice (self_aw_coordinates hu e f).2 hz).sub continuous_subtype_val
  have hp : degreePart 5 1 (q t) =ᵐ[σ] fun η => Matrix.toEuclideanLin (A₀ t) (η : 𝔽) :=
    (self_angular_linear (b := q t) cq).1
  symm
  refine self_oc_four_mass (A₀ t) (V := V t) fun k => ?_
  filter_upwards [hp] with η hη
  exact congrArg (fun v : 𝔽 => v k) hη

end HarmonicMap
