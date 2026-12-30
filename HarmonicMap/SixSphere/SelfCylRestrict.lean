module

public import HarmonicMap.SixSphere.SelfCylSpan
public import HarmonicMap.SixSphere.SelfCylConstant
public import HarmonicMap.SixSphere.SelfCylHorizontal
public import HarmonicMap.SixSphere.SelfCylProfileMul
public import HarmonicMap.SixSphere.SelfCylReconstruct
import Mathlib.Tactic.Positivity

/-!
# Restriction of a single round harmonic

III.2A.1 and III.4E.3 of `main.tex`. Recover a positive
degree harmonic from its lower neighbors in the seven frame
directions. Each multiplication raises the degree bound by one.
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

variable {e : OrthonormalBasis (Fin 7) ℝ 𝔼}

private theorem cyl_raise {j : ℕ} {φ : 𝓛} {U : ℝ → 𝓗}
    (hu : U ∈ selfCylSpan j) (h : selfCylProfile e φ U) (i : Fin 7) :
    ∃ W ∈ selfCylSpan (j + 1), selfCylProfile e (sphereMul 6 (e i) φ) W := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · exact ⟨_, self_cyl_vertical hu, self_cyl_profile_last h⟩
  · exact ⟨_, self_cyl_horizontal hu _, self_cyl_profile_succ h k⟩

/-- The restriction of a degree-j harmonic uses separated terms of degree at most j. -/
theorem self_cyl_restrict (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {j : ℕ} {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 j) :
    ∃ U ∈ selfCylSpan j, selfCylProfile e φ U := by
  induction j generalizing φ with
  | zero =>
    obtain ⟨v, hv, h⟩ := self_cyl_zero_out e hφ
    exact ⟨_, self_cyl_span_atom (n := 0) (by decide) hv, h⟩
  | succ j ih =>
    let F := fun i => sphereMul 6 (e i) (dirStep 6 j (e i) φ)
    have h (i : Fin 7) :
        ∃ W ∈ selfCylSpan (j + 1), selfCylProfile e (F i) W := by
      obtain ⟨U, hu, hp⟩ := ih (dirStep_mem j (e i) φ)
      exact cyl_raise hu hp i
    choose W hw hr using h
    have hsum := self_cyl_profile_sum Finset.univ F W (fun i _ => hr i)
    let c := 2 * (j : ℝ) + (6 : ℕ) + 1
    let t := ((j : ℝ) + 1)⁻¹
    have he : c • (∑ i, F i) = ((j : ℝ) + 1) • φ := self_cyl_reconstruct e j hφ
    have hd : t • (c • (∑ i, F i)) = φ := by
      rw [he]
      exact inv_smul_smul₀ (by positivity : (j : ℝ) + 1 ≠ 0) φ
    refine ⟨t • c • ∑ i, W i, Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.sum_mem _ (fun i _ => hw i))), ?_⟩
    have hφ' := self_cyl_profile_smul t (self_cyl_profile_smul c hsum)
    rw [hd] at hφ'
    exact hφ'

end HarmonicMap
