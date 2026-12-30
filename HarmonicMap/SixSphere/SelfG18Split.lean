module

public import HarmonicMap.SixSphere.SelfFrameReflection
public import HarmonicMap.SixSphere.SelfRotationZero

/-!
# The six mixed quadratic summands

III.1.26, `main.tex` lines 10158–10172 and 10196–10206. On the
mixed input isolate the slice with indices i and seven by a
second coordinate reflection. The two lowering maps determine
a quadratic uniquely, so the slices reconstruct the input.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "k" => Fin.last 6

/-- A quadratic harmonic is determined by its twice-lowered slices. -/
theorem self_quadratic_ext (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (h : ∀ c d, dirStep 6 0 (e d) (dirStep 6 1 (e c) φ) =
      dirStep 6 0 (e d) (dirStep 6 1 (e c) ψ)) : φ = ψ := by
  have he := (self_rotation_quadratic e ((sphericalHarmonic 6 2).sub_mem hφ hψ)).1
  simp only [map_sub, h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero] at he
  by_contra hn
  have hne := sub_ne_zero.mpr hn
  exact (ne_of_gt (by positivity : 0 < 2 / 63 * ‖φ - ψ‖ ^ 2)) he.symm

private theorem mixed_sign {E : Type*} [AddCommGroup E] [Module ℝ E]
    (i : Fin 6) (c d : Fin 7) (v : E) (hv : (c = k ↔ d = k) → v = 0) :
    (2 : ℝ)⁻¹ • (v - if c = i.castSucc ↔ d = i.castSucc then v else -v) =
      if (c = i.castSucc ∧ d = k) ∨ (c = k ∧ d = i.castSucc) then v else 0 := by
  have hi := Fin.castSucc_ne_last i
  split_ifs with h₁ h₂ h₂
  · exfalso
    grind only
  · rw [sub_self, smul_zero]
  · rw [sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · rw [hv (by grind only), neg_zero, sub_self, smul_zero]

private theorem mixed_pick (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2)
    (hm : ∀ c d, (c = k ↔ d = k) → dirStep 6 0 (e d) (dirStep 6 1 (e c) φ) = 0)
    (i : Fin 6) :
    let C := fun c d (ψ : 𝓛) => dirStep 6 0 (e d) (dirStep 6 1 (e c) ψ)
    ∃ p ∈ sphericalHarmonic 6 2, ∀ c d, C c d p =
      if (c = i.castSucc ∧ d = k) ∨ (c = k ∧ d = i.castSucc) then C c d φ else 0 := by
  intro C
  obtain ⟨R, hr, he⟩ := self_axis_flip e i.castSucc
  obtain ⟨T, hT, ha, hm'⟩ := self_axis_pullback hr e
    (fun a => if i.castSucc = a then (-1 : ℝ) else 1) he
  have h₀ := self_reflection_constants ha
  have ht := self_flip_degree e hT h₀ hm'
  refine ⟨(2 : ℝ)⁻¹ • (φ - T φ), Submodule.smul_mem _ _
    (Submodule.sub_mem _ hφ ((ht 2).1 _ hφ)), ?_⟩
  intro c d
  have h := self_reflection_slice e i.castSucc h₀ (fun j => (ht j).2.2) φ c d
  dsimp only at h
  unfold C
  rw [map_smul, map_sub, map_smul, map_sub, h]
  exact mixed_sign i c d _ (hm c d)

/-- Exact splitting of a mixed quadratic into the six coordinate pairs. -/
theorem self_g_eighteen_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2)
    (hm : ∀ c d, (c = k ↔ d = k) → dirStep 6 0 (e d) (dirStep 6 1 (e c) φ) = 0) :
    ∃ P : Fin 6 → 𝓛, (∀ i, P i ∈ sphericalHarmonic 6 2) ∧
      (∀ i c d, ¬ ((c = i.castSucc ∧ d = k) ∨ (c = k ∧ d = i.castSucc)) →
        dirStep 6 0 (e d) (dirStep 6 1 (e c) (P i)) = 0) ∧
      ∑ i, P i = φ := by
  let C := fun c d (ψ : 𝓛) => dirStep 6 0 (e d) (dirStep 6 1 (e c) ψ)
  have pick (i : Fin 6) : ∃ p ∈ sphericalHarmonic 6 2,
      ∀ c d, C c d p =
        if (c = i.castSucc ∧ d = k) ∨ (c = k ∧ d = i.castSucc) then C c d φ else 0 := by
    exact mixed_pick e hφ hm i
  choose P hp hc using pick
  refine ⟨P, hp, fun i c d h => (hc i c d).trans (ite_eq_right h), ?_⟩
  refine self_quadratic_ext e (Submodule.sum_mem _ fun i _ => hp i) hφ ?_
  intro c d
  rw [map_sum]
  simp only [map_sum]
  change (∑ i, C c d (P i)) = C c d φ
  simp_rw [hc]
  by_cases h : c = k ↔ d = k
  · have h0 : C c d φ = 0 := hm c d h
    simp [h0]
  by_cases hd : d = k
  · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (show c ≠ k by tauto)
    subst c
    simp only [Fin.castSucc_ne_last i, false_and, or_false]
    simp [hd]
  · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hd
    have hc' : c = k := by tauto
    subst d
    simp only [Fin.castSucc_ne_last i, and_false, false_or]
    simp [hc']

end HarmonicMap
