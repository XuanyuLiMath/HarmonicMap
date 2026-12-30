module

public import HarmonicMap.Defs.SelfCyl

/-!
# Angular projection on a finite expansion

III.2A.1 and III.4E.3 of `main.tex`. The cutoff in height
lets us work with functions on the full real line. Projecting
in the angular variable either retains or kills a generator.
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

/-- A separated function belongs to the filtration at its total degree and above. -/
theorem self_cyl_span_atom {n k j : ℕ} (h : n + k ≤ j)
    {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 k) : selfCylAtom n k v ∈ selfCylSpan j :=
  Submodule.subset_span ⟨n, k, h, v, hv, rfl⟩

/-- Multiplying by the vertical coordinate adds one to the degree bound. -/
theorem self_cyl_vertical {j : ℕ} {U : ℝ → 𝓗} (hu : U ∈ selfCylSpan j) :
    (fun z : ℝ => z • U z) ∈ selfCylSpan (j + 1) := by
  change (id : ℝ → ℝ) • U ∈ selfCylSpan (j + 1)
  unfold selfCylSpan at hu
  induction hu using Submodule.span_induction with
  | mem U h =>
    obtain ⟨n, k, hd, v, hv, rfl⟩ := h
    have he : (id : ℝ → ℝ) • selfCylAtom n k v = selfCylAtom (n + 1) k v := by
      funext z
      change z • selfCylAtom n k v z = _
      by_cases hz : z ∈ Icc (-1 : ℝ) 1
      · simp only [selfCylAtom, ite_eq_left hz, smul_smul,
          pow_succ', mul_assoc]
      · simp only [selfCylAtom, ite_eq_right hz, smul_zero]
    rw [he]
    exact self_cyl_span_atom (by omega) hv
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add U W _ _ h k => rw [smul_add]; exact Submodule.add_mem _ h k
  | smul c U _ h =>
    have he : (id : ℝ → ℝ) • (c • U) = c • ((id : ℝ → ℝ) • U) := by
      funext z
      exact smul_comm z c (U z)
    rw [he]
    exact Submodule.smul_mem _ _ h

private theorem cyl_atom_project (i n k : ℕ) {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 k) :
    (fun z => (sphericalHarmonic 5 i).starProjection (selfCylAtom n k v z)) =
      if i = k then selfCylAtom n k v else 0 := by
  by_cases hi : i = k
  · subst i
    rw [ite_eq_left (rfl : k = k)]
    funext z
    by_cases hz : z ∈ Icc (-1 : ℝ) 1
    · rw [selfCylAtom, ite_eq_left hz, map_smul, Submodule.starProjection_eq_self_iff.mpr hv]
    · rw [selfCylAtom, ite_eq_right hz, map_zero]
  have ho : v ∈ (sphericalHarmonic 5 i)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun w hw =>
      sphericalHarmonic_orthogonalFamily 5 hi ⟨w, hw⟩ ⟨v, hv⟩
  have h : (sphericalHarmonic 5 i).starProjection v = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) (by simpa using ho)
  funext z
  simp only [selfCylAtom, ite_eq_right hi, apply_ite, map_smul, map_zero, h,
    smul_zero, ite_self, Pi.zero_apply]

/-- Angular projection preserves every finite span and vanishes above the degree bound. -/
theorem self_cyl_project (i : ℕ) {j : ℕ} {U : ℝ → 𝓗} (hu : U ∈ selfCylSpan j) :
    let V := fun z => (sphericalHarmonic 5 i).starProjection (U z)
    V ∈ selfCylSpan j ∧ (j < i → V = 0) := by
  let P := (sphericalHarmonic 5 i).starProjection.toLinearMap.compLeft ℝ
  change P U ∈ selfCylSpan j ∧ (j < i → P U = 0)
  unfold selfCylSpan at hu
  induction hu using Submodule.span_induction with
  | mem U h =>
    obtain ⟨n, k, hd, v, hv, rfl⟩ := h
    have he : P (selfCylAtom n k v) = if i = k then selfCylAtom n k v else 0 :=
      cyl_atom_project i n k hv
    rw [he]
    split
    · exact ⟨self_cyl_span_atom hd hv, fun _ => by omega⟩
    · exact ⟨Submodule.zero_mem _, fun _ => rfl⟩
  | zero =>
    rw [map_zero]
    exact ⟨Submodule.zero_mem _, fun _ => rfl⟩
  | add U W _ _ h k =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ h.1 k.1, fun ht => by rw [h.2 ht, k.2 ht, add_zero]⟩
  | smul c U _ h =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ _ h.1, fun ht => by rw [h.2 ht, smul_zero]⟩

end HarmonicMap
