module

public import HarmonicMap.Defs.Link
public import HarmonicMap.SixSphere.SelfAngularCoordinates
public import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.Calculus.HomExt
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# The degree-four trace moment

III.4A.4, `main.tex` lines 13850–13864. In angular coordinates the
strong trace contributes one radius factor. The remaining weight in
(4A.3) is even, so the odd part of the angular average integrates to zero.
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

/-- The spherical trace moment equals the weighted even angular mean in (4A.3). -/
theorem self_wh_trace {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
    let L := fun ξ : 𝕊 => ∑ i : Fin 6, ⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪u ξ, f i.castSucc⟫
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    (∫ ξ, z ξ ^ 2 * (z ξ ^ 2 - 3 / 11) * L ξ ∂μ) =
      ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * ((F t + F (-t)) / 2) ∂ν := by
  intro B a ν r X z L Ω F
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', P, hB, h, hc, hp, hi, hz, -⟩ := self_angular_coordinates e
  have hB' : ⇑B' = B := funext hB
  rw [hB'] at hi hz
  have hX (t : ℝ) (η : 𝕋) : ⟪X t η, a⟫ = t := hz _ _
  have hP (t : ℝ) (η : 𝕋) : P (X t η) = r t • (η : 𝔽) := hi _ _
  let T := fun ξ : 𝔼 => ∑ i : Fin 6, ⟪ξ, e i.castSucc⟫ * ⟪u ξ, f i.castSucc⟫
  have hT (t : ℝ) (η : 𝕋) : T (X t η) = r t * ⟪u (X t η), Ω (η : 𝔽)⟫ := by
    simp only [T, Ω, ← hc, hP, PiLp.smul_apply, smul_eq_mul, inner_sum,
      real_inner_smul_right, Finset.mul_sum, mul_assoc]
  let G := fun ξ : 𝔼 => ⟪ξ, a⟫ ^ 2 * (⟪ξ, a⟫ ^ 2 - 3 / 11) * T ξ
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cz : Continuous z := continuous_subtype_val.inner continuous_const
  have cL : Continuous L := continuous_finsetSum _ fun i _ =>
    (continuous_subtype_val.inner continuous_const).mul (cu.inner continuous_const)
  have cg : Continuous fun ξ : 𝕊 => G ξ :=
    ((cz.pow 2).mul ((cz.pow 2).sub continuous_const)).mul cL
  obtain ⟨ig, eg⟩ := self_angular_fubini B' a h ha P hp G (integrable_sphere_of_continuous 6 _ cg)
  rw [hB'] at ig eg
  let W := fun t => r t * t ^ 2 * (t ^ 2 - 3 / 11)
  have he (t : ℝ) : (∫ η, G (X t η) ∂σ) = W t * F t := by
    unfold F
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only [G, W]
    rw [hX, hT]
    ring
  have iw : Integrable (fun t => W t * F t) ν := ig.integral_prod_left.congr (ae_of_all _ he)
  have hr : MeasurePreserving (fun t : ℝ => -t) ν ν := self_angular_reflect a
  have iw' : Integrable (fun t => W (-t) * F (-t)) ν := hr.integrable_comp_of_integrable iw
  have er : (∫ t, W (-t) * F (-t) ∂ν) = ∫ t, W t * F t ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => W t * F t)
  refine eg.trans ((integral_congr_ae (ae_of_all _ he)).trans ?_)
  refine (self_pair_mean (H := fun t => W t * ((F t + F (-t)) / 2)) iw iw' rfl er
    (ae_of_all _ fun t => ?_)).2.symm
  dsimp only [W, r]
  rw [neg_sq]
  ring

end HarmonicMap
