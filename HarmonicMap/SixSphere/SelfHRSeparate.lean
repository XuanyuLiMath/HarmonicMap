module

public import HarmonicMap.SixSphere.SelfHRLeading
public import HarmonicMap.SixSphere.SelfHRLower
public import HarmonicMap.SixSphere.SelfCylRestrict
public import HarmonicMap.SixSphere.SelfCylExtend
public import HarmonicMap.SixSphere.SelfCylSplit
public import HarmonicMap.SixSphere.SelfCylBlocks
public import HarmonicMap.SixSphere.SelfCylUnique

/-!
# Identifying a first angular column

III.3B.3 and III.6A.1 of `main.tex`. Orthogonality to the lower monomials
and a nonzero leading coefficient determine the radial factor
without any recurrence for higher degrees.
-/

open MeasureTheory Metric Set Submodule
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

private theorem hr_separate_zero {j : ℕ} {φ : 𝓛}
    (hp : φ ∈ selfCylRound j) (hq : φ ∈ sphericalHarmonic 6 (j + 1)) : φ = 0 := by
  have h : selfCylRound j ≤ (ℝ ∙ φ)ᗮ := by
    apply Submodule.span_le.mpr
    rintro ψ ⟨k, hk, hψ⟩
    exact mem_orthogonal_singleton_iff_inner_right.mpr
      (sphericalHarmonic_orthogonalFamily 6 (by omega : j + 1 ≠ k) ⟨φ, hq⟩ ⟨ψ, hψ⟩)
  exact inner_self_eq_zero.mp (mem_orthogonal_singleton_iff_inner_right.mp (h hp))

/-- A first angular projection in round degree j + 1 is the corresponding radial factor
times a single angular harmonic. -/
theorem self_hr_separate (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {j : ℕ} {f : ℝ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hf : ∀ w ∈ sphericalHarmonic 5 1,
      (fun z => f z • w) - selfCylAtom j 1 (b • w) ∈ selfCylSpan j)
    {φ q : 𝓛} (hp : φ ∈ sphericalHarmonic 6 (j + 1))
    (hq : q ∈ sphericalHarmonic 6 (j + 1))
    {U : ℝ → 𝓗} (hu : selfCylProfile e φ U)
    (hw : selfCylProfile e q (fun z => (sphericalHarmonic 5 1).starProjection (U z))) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ n : ℕ, n < j → (∫ z, f z * (z ^ n * Real.sqrt (1 - z ^ 2)) ∂ν) = 0) →
    ∃ v ∈ sphericalHarmonic 5 1, selfCylProfile e q (fun z => f z • v) := by
  intro a ν hm
  obtain ⟨W, hW, hφ⟩ := self_cyl_restrict e hp
  have hW' : selfCylProfile e q (fun z => (sphericalHarmonic 5 1).starProjection (W z)) :=
    self_cyl_congr hw fun z hz => congrArg _ (self_cyl_unique hφ hu z hz)
  obtain ⟨v, hv, hd⟩ := self_hr_leading hb hf hW
  obtain ⟨ψ, hψ, hV⟩ := self_cyl_extend e hd
  have hv' := self_cyl_profile_sub hW' hV
  rw [sub_sub_cancel] at hv'
  have hr : q - ψ ∈ selfCylRound (j + 1) :=
    Submodule.sub_mem _ (self_cyl_round_mem le_rfl hq) (self_cyl_round_mono (by omega) hψ)
  have hs := self_hr_lower e hv hv' hr hm
  have hz : ψ = 0 := hr_separate_zero hψ (by
    simpa only [sub_sub_cancel] using (sphericalHarmonic 6 (j + 1)).sub_mem hq hs)
  rw [hz, sub_zero] at hv'
  exact ⟨v, hv, hv'⟩

end HarmonicMap
