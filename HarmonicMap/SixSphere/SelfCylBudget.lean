module

public import HarmonicMap.SixSphere.SelfCylMeridian
public import HarmonicMap.SixSphere.SelfCylSlice
public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfWJIntegrable
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Link.Hessian
import Mathlib.Tactic.Linarith

/-!
# One angular mode in the round Dirichlet series

III.2A.1 and III.4E.3 of `main.tex`. The projected velocity
is determined by the values on interior latitudes. This permits
changes in all other angular modes before estimating the energy.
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

private theorem cyl_cost_integrable (a : 𝔼) (ha : ‖a‖ = 1)
    {V D : ℝ → 𝓗} (hv : ContinuousOn V (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => (‖D t‖ ^ 2 + c * ‖V t‖ ^ 2) / (1 - t ^ 2)) ν := by
  intro ν
  have hc : ContinuousOn (fun t => ‖D t‖ ^ 2 + c * ‖V t‖ ^ 2) (Icc (-1) 1) :=
    (hd.norm.pow 2).add (continuousOn_const.mul (hv.norm.pow 2))
  refine (self_wj_integrable a ha (continuous_const (y := 0)) hc 1).congr ?_
  exact ae_of_all _ fun t => by simp only [zero_add, mul_one, div_eq_inv_mul]

private theorem cyl_cost_unique {V D W G : ℝ → 𝓗}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, V t = W t)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt V ((1 - t ^ 2)⁻¹ • D t) t)
    (hg : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ • G t) t)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : D t = G t := by
  have hs : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  apply smul_right_injective _ (inv_ne_zero hs.ne')
  refine (hd t ht).unique ((hg t ht).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  exact h z (Ioo_subset_Icc_self hz)

private theorem cyl_velocity_repr (i : ℕ) {U V D : ℝ → 𝓗} {F G : ℝ → 𝕋 → ℝ}
    (hp : ∀ t ∈ Icc (-1 : ℝ) 1, V t = (sphericalHarmonic 5 i).starProjection (U t))
    (hdv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt V ((1 - t ^ 2)⁻¹ • D t) t)
    (hu : ∀ z ∈ Icc (-1 : ℝ) 1, ⇑(U z) =ᵐ[σ] F z)
    (cg : ContinuousOn (Function.uncurry G) (Set.prod (Icc (-1 : ℝ) 1) Set.univ))
    (dg : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun z => harmonicProj 5 i (F z))
      ((1 - t ^ 2)⁻¹ • harmonicProj 5 i (G t)) t)
    (t : ℝ) (ht : 0 < 1 - t ^ 2) :
    ∃ g : 𝓗, ⇑g =ᵐ[σ] G t ∧ D t = (sphericalHarmonic 5 i).starProjection g := by
  have hV (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : V z = harmonicProj 5 i (F z) :=
    (hp z hz).trans (harmonicProj_of_ae_eq (hu z hz).symm).symm
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
  have ht₀ := Ioo_subset_Icc_self ht'
  have he : D t = harmonicProj 5 i (G t) := cyl_cost_unique hV hdv dg ht'
  have : CompactSpace 𝕋 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have c : Continuous (fun η : 𝕋 => (t, η)) := continuous_const.prodMk continuous_id
  have cg' : Continuous (G t) := cg.comp_continuous c fun η => ⟨ht₀, mem_univ η⟩
  let g : 𝓗 := ContinuousMap.toLp 2 σ ℝ ⟨G t, cg'⟩
  have hg : ⇑g =ᵐ[σ] G t := ContinuousMap.coeFn_toLp (p := 2) («μ» := σ) (𝕜 := ℝ) ⟨G t, cg'⟩
  exact ⟨g, hg, he.trans (harmonicProj_of_ae_eq hg.symm)⟩

private theorem cyl_cost_point {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ w, B w = ∑ k : Fin 6, (w k : ℝ) • e k.castSucc)
    (hb : ∀ w, ⟪B w, e (Fin.last 6)⟫ = (0 : ℝ))
    (i : ℕ) {U V D : ℝ → 𝓗}
    (hp : ∀ t ∈ Icc (-1 : ℝ) 1, V t = (sphericalHarmonic 5 i).starProjection (U t))
    (hdv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt V ((1 - t ^ 2)⁻¹ • D t) t) :
    let a := e (Fin.last 6)
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    (∀ z ∈ Icc (-1 : ℝ) 1, ⇑(U z) =ᵐ[σ] fun η => y (X z η)) →
    ∀ t : ℝ, 0 < 1 - t ^ 2 →
      (‖D t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V t‖ ^ 2) / (1 - t ^ 2) ≤
      ∫ η : 𝕋, gradNormSq (homExt y) (X t η) ∂σ := by
  intro a X hu t ht
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let G := fun t η => fderiv ℝ (homExt y) (X t η) a
  obtain ⟨cg, -, -, dg⟩ := self_cyl_meridian hy B a hb ha i
  obtain ⟨g, hg, he⟩ := cyl_velocity_repr i (F := fun z η => y (X z η)) (G := G)
    hp hdv hu cg dg t ht
  have ht₀ : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
  rw [hp t ht₀, he]
  exact self_cyl_slice hy e B hB hb t ht i (hu t ht₀) hg

/-- A smooth field pays for the energy of any one of its angular components. -/
theorem self_cyl_budget {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U V D : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (i : ℕ)
    (hv : ContinuousOn V (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hp : ∀ t ∈ Icc (-1 : ℝ) 1, V t = (sphericalHarmonic 5 i).starProjection (U t))
    (hdv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt V ((1 - t ^ 2)⁻¹ • D t) t) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun t => (‖D t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V t‖ ^ 2) / (1 - t ^ 2)
    let E := fun j => sphericalEigenvalue 6 j * ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2
    Integrable A ν ∧ Summable E ∧ (∫ t, A t ∂ν) ≤ ∑' j, E j := by
  intro a ν A E
  obtain ⟨y, hy, hφ, hu⟩ := h
  obtain ⟨B, hB, hb, hb'⟩ := self_angular_frame e
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hA : Integrable A ν := cyl_cost_integrable a ha hv hd _
  have hE : HasSum E (∫ ξ : 𝕊, gradNormSq (homExt y) ξ ∂μ) := by
    refine (sphere_dirichlet_parseval 6 y hy).congr_fun fun j => ?_
    rw [harmonicComponentSq_eq_normSq, harmonicProj_of_ae_eq hφ.symm]
  refine ⟨hA, hE.summable, ?_⟩
  have hi := integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq hy)
  obtain ⟨hI, hF⟩ := self_angular_fubini B a hb ha _ hb' (gradNormSq (homExt y)) hi
  rw [hE.tsum_eq, hF]
  refine integral_mono_ae hA hI.integral_prod_left ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  refine cyl_cost_point hy e B hB hb i hp hdv ?_ t ht
  intro z hz
  simp only [hB]
  exact hu z hz

end HarmonicMap
