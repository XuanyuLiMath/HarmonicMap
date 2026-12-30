module

public import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Linarith

/-!
# Subtracting finitely many harmonic components

III.2A.1 and III.4E.3 of `main.tex`. Distinct spherical degrees are
orthogonal. Within a selected degree the removed component is orthogonal
to the remainder, so its squared norm subtracts from the degree mass.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝓛 " d:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))

private theorem cyl_subtract_projection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : ℕ → Submodule ℝ V) [∀ j, (K j).HasOrthogonalProjection]
    (φ : V) (g : ℕ → V) (hg : ∀ j, g j ∈ K j) (ho : ∀ j, ⟪g j, φ - g j⟫ = 0)
    (hzero : ∀ j k, j ≠ k → (K j).starProjection (g k) = 0) (N : Finset ℕ) :
    (∀ j, (K j).starProjection (φ - ∑ k ∈ N, g k) =
      (K j).starProjection φ - (if j ∈ N then g j else 0)) ∧
    (∀ j, ‖(K j).starProjection (φ - ∑ k ∈ N, g k)‖ ^ 2 =
      ‖(K j).starProjection φ‖ ^ 2 - (if j ∈ N then ‖g j‖ ^ 2 else 0)) := by
  have hsub (j : ℕ) : (K j).starProjection (φ - ∑ k ∈ N, g k) =
      (K j).starProjection φ - (if j ∈ N then g j else 0) := by
    rw [map_sub, map_sum]
    congr 1
    by_cases hj : j ∈ N
    · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem j hj]
      · exact Submodule.starProjection_eq_self_iff.mpr (hg j)
      · exact fun k _ hk => hzero j k hk.symm
    · rw [ite_eq_right hj]
      exact Finset.sum_eq_zero fun k hk => hzero j k (fun h => hj (h.symm ▸ hk))
  refine ⟨hsub, fun j => ?_⟩
  rw [hsub]
  by_cases hj : j ∈ N
  · have h := ho j
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at h
    rw [ite_eq_left hj, ite_eq_left hj, norm_sub_sq_real,
      Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (hg j)]
    linarith only [h]
  · simp [hj]

/-- Orthogonal subtraction changes only the selected degrees and their masses. -/
theorem self_cyl_subtract {d : ℕ} [NeZero d] (φ : 𝓛 d) (g : ℕ → 𝓛 d)
    (hg : ∀ j, g j ∈ sphericalHarmonic d j) (ho : ∀ j, ⟪g j, φ - g j⟫ = 0)
    (N : Finset ℕ) :
    (∀ j, harmonicProj d j ⇑(φ - ∑ k ∈ N, g k) =
      harmonicProj d j φ - (if j ∈ N then g j else 0)) ∧
    (∀ j, ‖harmonicProj d j ⇑(φ - ∑ k ∈ N, g k)‖ ^ 2 =
      ‖harmonicProj d j φ‖ ^ 2 - (if j ∈ N then ‖g j‖ ^ 2 else 0)) := by
  have hp (j : ℕ) (X : 𝓛 d) : harmonicProj d j X = (sphericalHarmonic d j).starProjection X :=
    harmonicProj_of_ae_eq (Φ := X) Filter.EventuallyEq.rfl
  have hzero (j k : ℕ) (h : j ≠ k) : (sphericalHarmonic d j).starProjection (g k) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    exact fun v hv => sphericalHarmonic_orthogonalFamily d h ⟨v, hv⟩ ⟨g k, hg k⟩
  simp_rw [hp]
  exact cyl_subtract_projection (sphericalHarmonic d) φ g hg ho hzero N

end HarmonicMap
