module

public import HarmonicMap.SixSphere.SelfHRLower
public import HarmonicMap.SixSphere.SelfCylExtend
public import HarmonicMap.SixSphere.SelfCylLinear

/-!
# Radial test harmonics

III.3B.3 and III.6A.1 of `main.tex`. A polynomial of height degree j
times the radius yields a test in round degree j + 1, when it is
orthogonal to all lower height terms on angular degree one.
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

/-- Lift any degree-one angular test with the given radial factor. -/
theorem self_hr_test (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {j : ℕ} {f : ℝ → ℝ} {b : ℝ}
    (hf : ∀ w ∈ sphericalHarmonic 5 1,
      (fun z => f z • w) - selfCylAtom j 1 (b • w) ∈ selfCylSpan j)
    {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 1) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ n : ℕ, n < j → (∫ z, f z * (z ^ n * Real.sqrt (1 - z ^ 2)) ∂ν) = 0) →
    ∃ ψ ∈ sphericalHarmonic 6 (j + 1), selfCylProfile e ψ (fun z => f z • v) := by
  intro a ν hm
  obtain ⟨χ, hχ, hU⟩ := self_cyl_extend e (hf v hv)
  obtain ⟨φ, hφ, hW⟩ := self_cyl_extend_atom e j ((sphericalHarmonic 5 1).smul_mem b hv)
  have h := self_cyl_profile_add hU hW
  rw [sub_add_cancel] at h
  have hr : χ + φ ∈ selfCylRound (j + 1) :=
    Submodule.add_mem _ (self_cyl_round_mono (by omega) hχ) hφ
  exact ⟨χ + φ, self_hr_lower e hv h hr hm, h⟩

end HarmonicMap
