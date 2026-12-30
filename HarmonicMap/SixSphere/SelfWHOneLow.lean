module

public import HarmonicMap.SixSphere.SelfWHOneCut
public import HarmonicMap.SixSphere.SelfCylField
public import HarmonicMap.SixSphere.SelfCylDecompose
import HarmonicMap.SixSphere.SelfCylFirst
import HarmonicMap.SixSphere.SelfCylTail
import HarmonicMap.SixSphere.SelfCylReflect

/-!
# The first angular mode of a smooth scalar field

III.4F.2 of `main.tex`. The matched linear term has no angular
degree one. In the odd component the quadratic term also vanishes.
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

local notation "𝓚" => sphericalHarmonic 5 1

/-- The two moment tests for the residual of a smooth component in (WH6). -/
theorem self_wh_one_low {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {j : ℕ} (hl : 2 ≤ j) (hj : j ≤ 3) {q : 𝓛} {S : ℝ → 𝓗} :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let G := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun k => harmonicProj 6 k (fun ξ : 𝕊 => y ξ)
    let V := G 1
    T (P 1) = -P 1 → (2 < j → P 2 = 0) →
    selfCylProfile e (P j) S →
    selfCylProfile e q (fun z => (𝓚).starProjection (S z)) →
    ContinuousOn V (Icc (-1) 1) ∧
      let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
      let h := fun t => r t * (if j = 2 then t else t ^ 2 - 1 / 9)
      ∃ v ∈ 𝓚, (∫ t, ‖h t • v‖ ^ 2 ∂ν) = ‖q‖ ^ 2 ∧
        ∀ w ∈ 𝓚, (∫ t, r t * ⟪V t - h t • v, w⟫ ∂ν) = 0 ∧
          (∫ t, h t * ⟪V t - h t • v, w⟫ ∂ν) = 0 := by
  intro I a F G ν P V h₁ h₂ hS hq
  let D := fun i z => harmonicProj 5 i (fun η => fderiv ℝ (homExt y) (F z η) a)
  obtain ⟨φ, U, hφ, h, hv⟩ := self_cyl_field hy e
  obtain ⟨W, p, hw, hp, hrow, -⟩ := self_cyl_decompose (V := G) (D := D) h hv
  have hP : P = fun k => (sphericalHarmonic 6 k).starProjection φ :=
    funext fun _ => harmonicProj_of_ae_eq hφ.symm
  rw [hP] at h₁ h₂ hS
  have hlin := self_cyl_linear (p := p 1) h₁ (hrow 1).1 (fun i =>
    self_cyl_reflect e hT h₀ hM (i := i) (hp 1 i).1 (hp 1 i).2.1
      (fun _ _ => Submodule.starProjection_apply_mem _ _))
  have hz (k) (hk : k < j) : p k 1 = 0 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact (hp 0 1).2.2 (by decide)
    · exact hlin
    · have ht := self_cyl_tail (P := fun k => (sphericalHarmonic 6 k).starProjection φ)
        (p := p) (fun i => (hrow i).2.1) (fun i k => (hp i k).2.2) 2
      exact (ht.2.2 (h₂ hk)).1 1
  exact ⟨(hv 1).2.1, self_wh_one_cut (p := fun k => p k 1) (W := W) hl hj h
    (hv 1).1 (hv 1).2.1 (fun k => (hw k).2) (fun k => (hp k 1).2.1) hz
    (hp j 1).1 hS hq⟩

end HarmonicMap
