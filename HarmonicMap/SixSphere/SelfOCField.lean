module

public import HarmonicMap.SixSphere.SelfECProfile
public import HarmonicMap.Sphere.DirStep
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# The odd quadratic field in the finite harmonic space

III.5D.3 of `main.tex`. The angular projection already takes values
in degree two. Applying the fixed projection into that subspace
therefore preserves the profile and its weighted radial derivative.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓗" => (sphericalHarmonic 5 2 : Type)

private theorem oc_field_neg (g : 𝕋 → ℝ) :
    harmonicProj 5 2 (fun η => -g η) = -harmonicProj 5 2 g := by
  by_cases hg : MemLp g 2 σ
  · simpa only [neg_one_mul, zero_mul, add_zero, neg_one_smul, zero_smul] using
      harmonicProj_linear_combo (j := 2) (-1) 0 hg.coeFn_toLp.symm hg.coeFn_toLp.symm
  · have hn : ¬MemLp (fun η => -g η) 2 σ := by
      intro h
      exact hg (by simpa only [Pi.neg_def, neg_neg] using h.neg)
    simp only [harmonicProj, dite_eq_right hg, dite_eq_right hn, neg_zero]

private theorem oc_field_lift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] {x X : ℝ → Fin 6 → H}
    (hx : ∀ t k, x t k ∈ V) (hX : ∀ t k, X t k ∈ V)
    (cx : ContinuousOn x (Icc (-1) 1)) (cX : ContinuousOn X (Icc (-1) 1))
    (ho : ∀ t ∈ Icc (-1) 1, x (-t) = -x t)
    (dx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t) :
    let y := fun t => WithLp.toLp 2 (fun k : Fin 6 => (⟨x t k, hx t k⟩ : V))
    let Y := fun t => WithLp.toLp 2 (fun k : Fin 6 => (⟨X t k, hX t k⟩ : V))
    ContinuousOn y (Icc (-1) 1) ∧ ContinuousOn Y (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, y (-t) = -y t) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t := by
  intro y Y
  let P : (Fin 6 → H) →L[ℝ] (Fin 6 → V) := ContinuousLinearMap.pi fun k =>
    V.orthogonalProjectionOnto.comp (ContinuousLinearMap.proj k)
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => ↥V)).symm.toContinuousLinearMap.comp P
  have hy : y = L ∘ x := by
    funext t
    refine PiLp.ext fun k => ?_
    exact (V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x t k, hx t k⟩).symm
  have hY : Y = L ∘ X := by
    funext t
    refine PiLp.ext fun k => ?_
    exact (V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨X t k, hX t k⟩).symm
  rw [hy, hY]
  refine ⟨L.continuous.comp_continuousOn cx, L.continuous.comp_continuousOn cX, ?_, ?_⟩
  · intro t ht
    exact (congrArg L (ho t ht)).trans (map_neg L (x t))
  · intro t ht
    exact (L.hasFDerivAt.comp_hasDerivAt t (dx t ht)).congr_deriv (map_smul L _ _)

/-- Continuity, oddness and radial derivative of the degree-two angular field. -/
theorem self_oc_field {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 2 (fun η : 𝕋 => D t η k)
    let y := fun t => WithLp.toLp 2 (fun k : Fin 6 => (⟨x t k, harmonicProj_mem 5 2 _⟩ : 𝓗))
    let Y := fun t => WithLp.toLp 2 (fun k : Fin 6 => (⟨X t k, harmonicProj_mem 5 2 _⟩ : 𝓗))
    ContinuousOn y (Icc (-1) 1) ∧ ContinuousOn Y (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, y (-t) = -y t) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t := by
  intro B a r Z q d F D x X y Y
  obtain ⟨cx, cX, dx⟩ := self_ec_profile hu e f (-1) 2
  refine oc_field_lift (sphericalHarmonic 5 2) (x := x) (X := X)
    (fun _ _ => harmonicProj_mem 5 2 _) (fun _ _ => harmonicProj_mem 5 2 _) cx cX ?_ dx
  intro t _
  have h (w : 𝔽) : F (-t) w = -F t w := by
    simp only [F, neg_neg, neg_one_smul, ← sub_eq_add_neg, ← smul_neg, neg_sub]
  funext k
  simp only [x, h, Pi.neg_apply, PiLp.neg_apply]
  exact oc_field_neg (fun η : 𝕋 => F t η k)

end HarmonicMap
