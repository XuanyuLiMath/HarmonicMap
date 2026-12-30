module

public import HarmonicMap.SixSphere.SelfWHOneReflect
public import HarmonicMap.SixSphere.SelfWHOneIntegrable
public import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.Link.Hessian
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Linarith

/-!
# Splitting the first angular energy by parity

III.4F.1 of `main.tex`. For (WH4), the involution preserves the kinetic and
potential terms separately. Its sign on the axial derivative reverses.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem wh_one_form_mean (z d d' v v' x x' y y' : ℝ)
    (h : (v ^ 2 + v' ^ 2) / 2 = y ^ 2 + y' ^ 2)
    (h' : (d ^ 2 + d' ^ 2) / 2 = x' ^ 2 + x ^ 2) :
    2 * (selfWHOneForm z x y + selfWHOneForm z x' y') =
      selfWHOneForm z d v + selfWHOneForm (-z) d' v' := by
  have hp : selfWRPotential (-z) = selfWRPotential z := by simp only [selfWRPotential, neg_sq]
  unfold selfWHOneForm
  simp only [neg_sq, hp]
  generalize selfWRPotential z = P
  generalize selfWRBc + 1.14 * (1 - z ^ 2) + selfWRSigma / (1 - z ^ 2) = b
  let c := P + 5 * (5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
    1.14 * (1 - 7 * z ^ 2) + selfWRSigma / (1 - z ^ 2))
  change 2 * (b * x ^ 2 + c * y ^ 2 + (b * x' ^ 2 + c * y' ^ 2)) =
    b * d ^ 2 + c * v ^ 2 + (b * d' ^ 2 + c * v' ^ 2)
  linarith only [congrArg (fun a => b * a) h', congrArg (fun a => c * a) h]

/-- Integrating the two separate energies gives the original first angular energy. -/
theorem self_wh_one_split {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (w : 𝔼) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let y := fun ξ => (⟪u ξ, w⟫ : ℝ)
    let g := fun ξ => (⟪conformalField u a ξ, w⟫ : ℝ)
    let E := fun ξ => (y ξ + y (-ξ)) / 2
    let O := fun ξ => (y ξ - y (-ξ)) / 2
    let V := fun (p : 𝔼 → ℝ) z => harmonicProj 5 1 (fun η : 𝕋 => p (F z η))
    let D := fun (p : 𝔼 → ℝ) z => harmonicProj 5 1
      (fun η : 𝕋 => fderiv ℝ (homExt p) (F z η) a)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let J := fun z => selfWHOneForm z ‖V g z‖ ‖V y z‖
    let K := fun p z => selfWHOneForm z ‖D p z‖ ‖V p z‖
    Integrable J ν ∧ (∫ z, K E z + K O z ∂ν) = ∫ z, J z ∂ν := by
  intro I a F y g E O V D ν J K
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ :=
    (contDiffOn_homExt_conformalField hu.contDiffOn a).inner ℝ contDiffOn_const
  obtain ⟨cv, cd, -⟩ := self_aw_projection hu e w 1
  have ij : Integrable J ν := (self_wh_one_integrable a ha cv cd).1
  have hr := self_angular_reflect a
  have hi : Integrable (fun z => J (-z)) ν := hr.integrable_comp_of_integrable ij
  have he : (∫ z, J (-z) ∂ν) = ∫ z, J z ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding J
  refine ⟨ij, (self_pair_mean (H := fun z => K E z + K O z) ij hi rfl he ?_).2⟩
  filter_upwards [(self_angular_poles a ha).1] with z hz
  obtain ⟨hf, hv⟩ := self_wh_one_reflect hy e z hz
  have hp := (self_cyl_parity hu w a).2.2.1
  have h₁ : D E z = V (fun ξ => (g ξ - g (-ξ)) / 2) z :=
    congrArg (harmonicProj 5 1) (funext fun η => (hp _ (hf η)).1)
  have h₂ : D O z = V (fun ξ => (g ξ + g (-ξ)) / 2) z :=
    congrArg (harmonicProj 5 1) (funext fun η => (hp _ (hf η)).2)
  dsimp only [K, J]
  rw [h₁, h₂]
  exact wh_one_form_mean _ _ _ _ _ _ _ _ _ hv (self_wh_one_reflect hg e z hz).2

end HarmonicMap
