module

public import HarmonicMap.SixSphere.SelfCylLinear

/-!
# The constant term of a separated expansion

III.2A.1 and III.4E.3 of `main.tex`. The radius and
height factors are one when both exponents vanish.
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

private theorem cyl_one (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let a : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
    let b : 𝓗 := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
    selfCylProfile e a (selfCylAtom 0 0 b) := by
  intro a b
  refine ⟨fun _ => 1, contDiffOn_const, MemLp.coeFn_toLp _, ?_⟩
  intro z hz
  have he : selfCylAtom 0 0 b z = b := by
    rw [selfCylAtom, ite_eq_left hz, pow_zero, pow_zero, mul_one, one_smul]
  rw [he]
  exact MemLp.coeFn_toLp _

private theorem cyl_const_smul (c : ℝ) (b : 𝓗) :
    c • selfCylAtom 0 0 b = selfCylAtom 0 0 (c • b) := by
  funext z
  by_cases hz : z ∈ Icc (-1 : ℝ) 1
  · simp only [Pi.smul_apply, selfCylAtom, ite_eq_left hz, pow_zero, mul_one, one_smul]
  · simp only [Pi.smul_apply, selfCylAtom, ite_eq_right hz, smul_zero]

/-- Round constants restrict to the constant angular mode. -/
theorem self_cyl_zero_out (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hp : φ ∈ sphericalHarmonic 6 0) :
    ∃ v ∈ sphericalHarmonic 5 0, selfCylProfile e φ (selfCylAtom 0 0 v) := by
  let a : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  let b : 𝓗 := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  rw [sphericalHarmonic_zero_eq] at hp ⊢
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, c • a = φ := Submodule.mem_span_singleton.mp hp
  refine ⟨c • b, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, ?_⟩
  rw [← cyl_const_smul]
  exact self_cyl_profile_smul c (cyl_one e)

/-- Every angular constant is the restriction of a round constant. -/
theorem self_cyl_zero_in (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 0) :
    ∃ φ ∈ sphericalHarmonic 6 0, selfCylProfile e φ (selfCylAtom 0 0 v) := by
  let a : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  let b : 𝓗 := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  rw [sphericalHarmonic_zero_eq] at hv ⊢
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, c • b = v := Submodule.mem_span_singleton.mp hv
  refine ⟨c • a, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, ?_⟩
  rw [← cyl_const_smul]
  exact self_cyl_profile_smul c (cyl_one e)

end HarmonicMap
