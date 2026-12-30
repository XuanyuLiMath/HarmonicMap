module

public import HarmonicMap.Defs.SelfCyl

/-!
# Linearity of the angular profiles

III.2A.1 and III.4E.3 of `main.tex`. Work with a single
smooth representative at every height, including the two poles.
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

variable {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ ψ : 𝓛} {U W : ℝ → 𝓗}

/-- The zero profile is represented by the zero function. -/
theorem self_cyl_profile_zero (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    selfCylProfile e 0 0 := by
  refine ⟨fun _ => 0, contDiffOn_const, Lp.coeFn_zero ℝ 2 μ, fun _ _ => Lp.coeFn_zero ℝ 2 σ⟩

/-- The sum of two profiles represents the sum of the round classes. -/
theorem self_cyl_profile_add (h : selfCylProfile e φ U) (h' : selfCylProfile e ψ W) :
    selfCylProfile e (φ + ψ) (U + W) := by
  obtain ⟨f, hf, hφ, hu⟩ := h
  obtain ⟨g, hg, hψ, hw⟩ := h'
  refine ⟨fun ξ => f ξ + g ξ, hf.add hg, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add φ ψ, hφ, hψ] with ξ he ha hb
    rw [he, Pi.add_apply, ha, hb]
  · intro z hz
    rw [Pi.add_apply]
    filter_upwards [Lp.coeFn_add (U z) (W z), hu z hz, hw z hz] with η he ha hb
    rw [he, Pi.add_apply, ha, hb]

/-- Scalar multiplication in the two spaces is compatible with taking profiles. -/
theorem self_cyl_profile_smul (c : ℝ) (h : selfCylProfile e φ U) :
    selfCylProfile e (c • φ) (c • U) := by
  obtain ⟨f, hf, hφ, hu⟩ := h
  refine ⟨fun ξ => c * f ξ, contDiffOn_const.mul hf, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c φ, hφ] with ξ he ha
    rw [he, Pi.smul_apply, ha, smul_eq_mul]
  · intro z hz
    rw [Pi.smul_apply]
    filter_upwards [Lp.coeFn_smul c (U z), hu z hz] with η he ha
    rw [he, Pi.smul_apply, ha, smul_eq_mul]

/-- A finite sum uses the same representative on the entire height interval. -/
theorem self_cyl_profile_sum {ι : Type*} (s : Finset ι) (F : ι → 𝓛) (G : ι → ℝ → 𝓗)
    (h : ∀ i ∈ s, selfCylProfile e (F i) (G i)) :
    selfCylProfile e (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact self_cyl_profile_zero e
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact self_cyl_profile_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj)))

end HarmonicMap
