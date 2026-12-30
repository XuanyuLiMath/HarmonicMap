module

public import HarmonicMap.SixSphere.SelfCylSpan

/-!
# Leading height term on angular degree one

III.3B.3 and III.6A.1 of `main.tex`. Separate the highest possible height
power from the terms of strictly lower round degree. We allow any
normalization of the leading coefficient.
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

private theorem hr_leading_atom {j : ℕ} {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hf : ∀ w ∈ sphericalHarmonic 5 1,
      (fun z => f z • w) - selfCylAtom j 1 (a • w) ∈ selfCylSpan j)
    {n k : ℕ} (hd : n + k ≤ j + 1) {w : 𝓗} (hw : w ∈ sphericalHarmonic 5 k) :
    ∃ v ∈ sphericalHarmonic 5 1,
      (fun z => (sphericalHarmonic 5 1).starProjection (selfCylAtom n k w z)) -
      (fun z => f z • v) ∈ selfCylSpan j := by
  let K := sphericalHarmonic 5 1
  let P := K.starProjection.toLinearMap.compLeft ℝ
  change ∃ v ∈ K, P (selfCylAtom n k w) - (fun z => f z • v) ∈ selfCylSpan j
  have hzero : (fun z => f z • (0 : 𝓗)) = 0 := funext fun _ => smul_zero _
  by_cases hk : 1 = k
  · subst k
    have hP : P (selfCylAtom n 1 w) = selfCylAtom n 1 w := by
      funext z
      change K.starProjection (selfCylAtom n 1 w z) = _
      have he : K.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr hw
      by_cases hz : z ∈ Icc (-1 : ℝ) 1 <;> simp [selfCylAtom, hz, he]
    rw [hP]
    rcases (show n ≤ j by omega).eq_or_lt with rfl | hn
    · refine ⟨a⁻¹ • w, K.smul_mem _ hw, ?_⟩
      have h₀ := hf (a⁻¹ • w) (K.smul_mem _ hw)
      rw [smul_inv_smul₀ ha] at h₀
      simpa only [neg_sub] using (selfCylSpan _).neg_mem h₀
    · refine ⟨0, K.zero_mem, ?_⟩
      rw [hzero, sub_zero]
      exact self_cyl_span_atom (by omega) hw
  · have ho : w ∈ Kᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun v hv =>
        sphericalHarmonic_orthogonalFamily 5 hk ⟨v, hv⟩ ⟨w, hw⟩
    have h₀ : K.starProjection w = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa using ho)
    have hP : P (selfCylAtom n k w) = 0 := by
      funext z
      change K.starProjection (selfCylAtom n k w z) = 0
      simp only [selfCylAtom, apply_ite, map_smul, map_zero, h₀, smul_zero, ite_self]
    exact ⟨0, K.zero_mem, by rw [hP, hzero, sub_zero]; exact Submodule.zero_mem _⟩

/-- Reduction modulo lower round degrees to a prescribed radial factor. -/
theorem self_hr_leading {j : ℕ} {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hf : ∀ w ∈ sphericalHarmonic 5 1,
      (fun z => f z • w) - selfCylAtom j 1 (a • w) ∈ selfCylSpan j)
    {U : ℝ → 𝓗} (hu : U ∈ selfCylSpan (j + 1)) :
    ∃ v ∈ sphericalHarmonic 5 1, (fun z => (sphericalHarmonic 5 1).starProjection (U z)) -
      (fun z => f z • v) ∈ selfCylSpan j := by
  let K := sphericalHarmonic 5 1
  let P := K.starProjection.toLinearMap.compLeft ℝ
  change ∃ v ∈ K, P U - (fun z => f z • v) ∈ selfCylSpan j
  have hzero : (fun z => f z • (0 : 𝓗)) = 0 := funext fun _ => smul_zero _
  unfold selfCylSpan at hu
  induction hu using Submodule.span_induction with
  | mem U h =>
    obtain ⟨n, k, hd, w, hw, rfl⟩ := h
    exact hr_leading_atom ha hf hd hw
  | zero => exact ⟨0, K.zero_mem, by rw [map_zero, hzero, sub_zero]; exact Submodule.zero_mem _⟩
  | add U V _ _ hU hV =>
    obtain ⟨u, hu, h₁⟩ := hU
    obtain ⟨v, hv, h₂⟩ := hV
    refine ⟨u + v, K.add_mem hu hv, ?_⟩
    have he : (fun z => f z • (u + v)) = (fun z => f z • u) + (fun z => f z • v) :=
      funext fun z => smul_add (f z) u v
    rw [map_add, he, add_sub_add_comm]
    exact (selfCylSpan _).add_mem h₁ h₂
  | smul c U _ h =>
    obtain ⟨u, hu, h₁⟩ := h
    refine ⟨c • u, K.smul_mem _ hu, ?_⟩
    have he : (fun z => f z • c • u) = c • (fun z => f z • u) :=
      funext fun z => smul_comm (f z) c u
    rw [map_smul, he, ← smul_sub]
    exact (selfCylSpan _).smul_mem c h₁

end HarmonicMap
