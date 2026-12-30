module

public import HarmonicMap.SixSphere.SelfWHOneEnergy
public import HarmonicMap.SixSphere.SelfWHOneOddCompare
public import HarmonicMap.SixSphere.SelfWHOneIntegrable
public import HarmonicMap.SixSphere.SelfCylOrdinary
public import HarmonicMap.SixSphere.SelfCylResolve
import HarmonicMap.SixSphere.SelfCylFirst
import HarmonicMap.SixSphere.SelfCylTail
import HarmonicMap.SixSphere.SelfCylUnique
import HarmonicMap.SixSphere.SelfCylMass
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The second radial bound for angular degree one

III.4F.1 of `main.tex`. The axial involution kills the linear contribution.
We keep the angular projection of the cubic from (RE11) in the
extra mass term in (WH4).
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

private theorem wh_cubic_match {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ q r : 𝓛} {U W : ℝ → 𝓗}
    (hu : selfCylProfile e φ U) (hw : selfCylProfile e φ W)
    (hq : selfCylProfile e q (fun t => (sphericalHarmonic 5 1).starProjection (U t)))
    (hr : selfCylProfile e r (fun t => (sphericalHarmonic 5 1).starProjection (W t))) :
    ‖r‖ ^ 2 = ‖q‖ ^ 2 := by
  rw [← (self_cyl_mass hq).2, ← (self_cyl_mass hr).2]
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles _ (e.norm_eq_one (Fin.last 6))).1] with t ht
  have he := self_cyl_unique hu hw t ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
  rw [he]

/-- Odd antipodal data in (WH4), with the cubic mass measured in the supplied profile. -/
theorem self_wh_one_odd {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {r : 𝓛} {R : ℝ → 𝓗} :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let D := fun i z => harmonicProj 5 i (fun η => fderiv ℝ (homExt y) (F z η) a)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let J := fun t => selfWHOneForm t ‖D 1 t‖ ‖V 1 t‖
    let M := ∫ t, ‖V 1 t‖ ^ 2 ∂ν
    (∀ j, P (2 * j) = 0) → T (P 1) = -P 1 →
    selfCylProfile e (P 3) R →
    selfCylProfile e r (fun t => (sphericalHarmonic 5 1).starProjection (R t)) →
    Integrable J ν ∧ 60 * M + 10 * (M - ‖r‖ ^ 2) ≤ ∫ t, J t ∂ν := by
  intro I a F V D ν P J M he h₁ hR hr
  obtain ⟨φ, U, hφ, h, hv⟩ := self_cyl_field hy e
  obtain ⟨W, p, hw, hp, hrow, hs⟩ := self_cyl_decompose (V := V) (D := D) h hv
  have hP : P = fun j => (sphericalHarmonic 6 j).starProjection φ :=
    funext fun _ => harmonicProj_of_ae_eq hφ.symm
  have hsum (j) : (∑ i ∈ Finset.range (j + 1), ‖p j i‖ ^ 2) = ‖P j‖ ^ 2 := by
    rw [hP]
    exact (hrow j).2.1
  have hh := self_cyl_ordinary hy e p (fun j i => (hp j i).2.2) hsum
    (fun i => (hs i).2.1) (fun i => (hs i).2.2.2) 1
  have hz (i : ℕ) : p (2 * i) 1 = 0 :=
    ((self_cyl_tail (P := P) (p := p) hsum (fun j k => (hp j k).2.2) (2 * i)).2.2 (he i)).1 1
  rw [hP] at h₁ hR
  have hlin := self_cyl_linear (p := p 1) h₁ (hrow 1).1 (fun i =>
    self_cyl_reflect e hT h₀ hM (i := i) (hp 1 i).1 (hp 1 i).2.1
      (fun _ _ => Submodule.starProjection_apply_mem _ _))
  have hval : sphericalEigenvalue 5 1 = 5 := by norm_num [sphericalEigenvalue]
  have hi := (hs 1).2.1
  dsimp only at hi hh
  rw [hval] at hi hh
  obtain ⟨iA, hb⟩ := self_wh_one_energy (p := fun j => p j 1) (W := W) (V := V) (D := D)
    h hv (fun j => (hw j).2) (fun j => (hp j 1).1) (fun j => (hp j 1).2.1)
    hz hlin (hs 1).1 hi hh
  obtain ⟨-, cv, cd, -⟩ := hv 1
  have ij : Integrable J ν := (self_wh_one_integrable a (e.norm_eq_one _) cv cd).1
  rw [wh_cubic_match (hw 3).2 hR (hp 3 1).2.1 hr]
  exact ⟨ij, hb.trans (self_wh_one_odd_compare (D := D 1) a (e.norm_eq_one _) cv hi iA ij)⟩

end HarmonicMap
