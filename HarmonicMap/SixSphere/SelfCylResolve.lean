module

public import HarmonicMap.SixSphere.SelfCylField
public import HarmonicMap.SixSphere.SelfCylDecompose
public import HarmonicMap.SixSphere.SelfCylReflect
public import HarmonicMap.SixSphere.SelfCylZonal
import HarmonicMap.SixSphere.SelfGPCubic

/-!
# Round and angular estimates for a scalar field

III.2A.1 and III.4E.3 of `main.tex`. The split records both
the zonal mass and the action of the involution of (RE11).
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

/-- Retain the profiles so that the low projections can be reused in III.4F. -/
theorem self_cyl_resolve_profiles {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let D := fun i z => harmonicProj 5 i (fun η => fderiv ℝ (homExt y) (F z η) a)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let A := fun i t => (‖D i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i t‖ ^ 2) / (1 - t ^ 2)
    ∃ p : ℕ → ℕ → 𝓛,
      (∀ j, ∃ W : ℝ → 𝓗, selfCylProfile e (P j) W ∧
        ∀ i, selfCylProfile e (p j i) (fun z => (sphericalHarmonic 5 i).starProjection (W z))) ∧
      (∀ j i, p j i ∈ sphericalHarmonic 6 j ∧ T (p j i) = ((-1 : ℝ) ^ (j + i)) • p j i ∧
        (j < i → p j i = 0)) ∧
      (∀ j, ‖p j 0‖ ^ 2 = (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ) ^ 2) ∧
      (∀ j, (∑ i ∈ Finset.range (j + 1), p j i) = P j ∧
        (∑ i ∈ Finset.range (j + 1), ‖p j i‖ ^ 2) = ‖P j‖ ^ 2 ∧
        ∀ i k, i ≠ k → ⟪p j i, p j k⟫ = 0) ∧
      ∀ i, HasSum (fun j => ‖p j i‖ ^ 2) (∫ t, ‖V i t‖ ^ 2 ∂ν) ∧
        Integrable (A i) ν ∧ Summable (fun j => sphericalEigenvalue 6 j * ‖p j i‖ ^ 2) ∧
        (∫ t, A i t ∂ν) ≤ ∑' j, sphericalEigenvalue 6 j * ‖p j i‖ ^ 2 := by
  intro I a F V D ν P A
  obtain ⟨φ, U, hφ, h, hv⟩ := self_cyl_field hy e
  obtain ⟨W, p, hw, hp, hr, hs⟩ := self_cyl_decompose (V := V) (D := D) h hv
  have hP : P = fun j => (sphericalHarmonic 6 j).starProjection φ :=
    funext fun _ => harmonicProj_of_ae_eq hφ.symm
  rw [hP]
  refine ⟨p, fun j => ⟨W j, (hw j).2, fun i => (hp j i).2.1⟩,
    fun j i => ?_, fun j => ?_, hr, hs⟩
  · obtain ⟨hm, hh, hz⟩ := hp j i
    exact ⟨hm, self_cyl_reflect e hT h₀ hM (i := i) hm hh
      (fun _ _ => Submodule.starProjection_apply_mem _ _), hz⟩
  · have hm := (sphericalHarmonic 6 j).starProjection_apply_mem φ
    have hz := self_cyl_zonal hm (hw j).2 (hp j 0).2.1
    have he := self_gp_projected (a := a) (e.norm_eq_one _) j (fun ξ : 𝕊 => y ξ)
      ((Lp.memLp φ).ae_eq hφ)
    rw [harmonicProj_of_ae_eq hφ.symm] at he
    exact hz.trans (congrArg (fun r : ℝ => r ^ 2) he)

/-- The mass and ordinary energy of each angular mode with the round reflection signs. -/
theorem self_cyl_resolve {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let D := fun i z => harmonicProj 5 i (fun η => fderiv ℝ (homExt y) (F z η) a)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let A := fun i t => (‖D i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i t‖ ^ 2) / (1 - t ^ 2)
    ∃ p : ℕ → ℕ → 𝓛,
      (∀ j i, p j i ∈ sphericalHarmonic 6 j ∧ T (p j i) = ((-1 : ℝ) ^ (j + i)) • p j i ∧
        (j < i → p j i = 0)) ∧
      (∀ j, ‖p j 0‖ ^ 2 = (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ) ^ 2) ∧
      (∀ j, (∑ i ∈ Finset.range (j + 1), p j i) = P j ∧
        (∑ i ∈ Finset.range (j + 1), ‖p j i‖ ^ 2) = ‖P j‖ ^ 2 ∧
        ∀ i k, i ≠ k → ⟪p j i, p j k⟫ = 0) ∧
      ∀ i, HasSum (fun j => ‖p j i‖ ^ 2) (∫ t, ‖V i t‖ ^ 2 ∂ν) ∧
        Integrable (A i) ν ∧ Summable (fun j => sphericalEigenvalue 6 j * ‖p j i‖ ^ 2) ∧
        (∫ t, A i t ∂ν) ≤ ∑' j, sphericalEigenvalue 6 j * ‖p j i‖ ^ 2 := by
  intro I a F V D ν P A
  obtain ⟨p, -, hp, hz, hr, hs⟩ := self_cyl_resolve_profiles hy e hT h₀ hM
  exact ⟨p, hp, hz, hr, hs⟩

end HarmonicMap
