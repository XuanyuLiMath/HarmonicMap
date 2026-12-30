module

public import HarmonicMap.SixSphere.SelfCylSubtract
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Passing from finite harmonic subtraction to the full series

III.2A.1 and III.4E.3 of `main.tex`. The common lower bound on the
remainders gives an upper bound on every finite sum of removed
energies. Nonnegativity then gives summability and the same lower
bound after removing all degrees.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 7)))

private theorem cyl_subtract_bound {A B : ℕ → ℝ} {L : ℝ} (hs : Summable A) (hn : 0 ≤ B)
    (hb : ∀ N : Finset ℕ, L ≤ ∑' j, (A j - (if j ∈ N then B j else 0))) :
    Summable (fun j => A j - B j) ∧ L ≤ ∑' j, (A j - B j) := by
  have h (N : Finset ℕ) : ∑ j ∈ N, B j ≤ (∑' j, A j) - L := by
    let F := fun j => if j ∈ N then B j else 0
    have hz : ∀ j ∉ N, F j = 0 := fun j hj => ite_eq_right hj
    have ht : HasSum F (∑ j ∈ N, B j) := by
      have he : ∑ j ∈ N, F j = ∑ j ∈ N, B j :=
        Finset.sum_congr rfl fun j hj => ite_eq_left hj
      rw [← he]
      exact hasSum_sum_of_ne_finset_zero hz
    exact le_sub_comm.mp ((hb N).trans_eq (hs.hasSum.sub ht).tsum_eq)
  have hB := summable_of_sum_le hn h
  refine ⟨hs.sub hB, ?_⟩
  rw [hs.tsum_sub hB]
  exact le_sub_comm.mp (hB.tsum_le_of_sum_le h)

/-- A uniform lower bound survives the subtraction of every orthogonal component. -/
theorem self_cyl_subtract_sum (φ : 𝓛) (g : ℕ → 𝓛)
    (hg : ∀ j, g j ∈ sphericalHarmonic 6 j) (ho : ∀ j, ⟪g j, φ - g j⟫ = 0)
    (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) {L : ℝ}
    (hs : Summable (fun j => c j * ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2))
    (hb : ∀ N : Finset ℕ,
      L ≤ ∑' j, c j * ‖(sphericalHarmonic 6 j).starProjection (φ - ∑ k ∈ N, g k)‖ ^ 2) :
    Summable (fun j => c j * (‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2 - ‖g j‖ ^ 2)) ∧
      L ≤ ∑' j, c j * (‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2 - ‖g j‖ ^ 2) := by
  have hp (j : ℕ) (X : 𝓛) : harmonicProj 6 j X = (sphericalHarmonic 6 j).starProjection X :=
    harmonicProj_of_ae_eq (Φ := X) Filter.EventuallyEq.rfl
  simp_rw [mul_sub]
  refine cyl_subtract_bound (B := fun j => c j * ‖g j‖ ^ 2) hs
    (fun j => mul_nonneg (hc j) (sq_nonneg _)) fun N => ?_
  refine (hb N).trans_eq (tsum_congr fun j => ?_)
  have h := (self_cyl_subtract (d := 6) φ g hg ho N).2 j
  rw [hp, hp] at h
  rw [h, mul_sub, mul_ite, mul_zero]

end HarmonicMap
