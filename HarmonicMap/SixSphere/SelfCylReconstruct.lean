module

public import HarmonicMap.Sphere.DirStepSums
import Mathlib.Tactic.Linarith

/-!
# Reconstructing a spherical harmonic from its lower steps

III.2A.1 and III.4E.3 of `main.tex`. Multiplying the lowered fields by
their respective coordinates and summing cancels the second lowering.
Polarization of the lowering norm identity determines the component
in the original degree.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (𝔼 n))

private theorem cyl_reconstruct_mem {d : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (𝔼 d)) (l : ℕ) {φ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) :
    (∑ i, sphereMul d (b i) (dirStep d l (b i) φ)) ∈ sphericalHarmonic d (l + 1) := by
  cases l with
  | zero =>
    exact Submodule.sum_mem _ fun i _ =>
      (sphereMul_mem_of_zero (b.norm_eq_one i) (dirStep_mem 0 (b i) φ)).1
  | succ l =>
    have h (i : ι) := (sphereMul_eq_dirStep_add (l := l) (b i)
      (dirStep_mem (l + 1) (b i) φ)).1
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
      sum_dirStep_second (l := l) b hφ, add_zero]
    exact Submodule.sum_mem _ fun i _ => dirStep_mem (l + 2) (b i) _

/-- A harmonic of positive degree is recovered by coordinate multiplication after lowering. -/
theorem self_cyl_reconstruct {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (𝔼 d)) (l : ℕ) {φ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 1) • (∑ i, sphereMul d (b i) (dirStep d l (b i) φ)) =
      ((l : ℝ) + 1) • φ := by
  let S := ∑ i, sphereMul d (b i) (dirStep d l (b i) φ)
  have hs : S ∈ sphericalHarmonic d (l + 1) := cyl_reconstruct_mem b l hφ
  have hp (ψ : 𝓛 d) (hψ : ψ ∈ sphericalHarmonic d (l + 1)) :
      ⟪ψ, (2 * (l : ℝ) + d + 1) • S - ((l : ℝ) + 1) • φ⟫ = (0 : ℝ) := by
    have hi := (sum_normSq_dirStep b l ((sphericalHarmonic d (l + 1)).add_mem hψ hφ)).1
    simp only [map_add, norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum] at hi
    unfold S
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sum,
      Finset.sum_congr rfl fun i _ => (inner_dirStep_left l (b i) ψ (dirStep_mem l (b i) φ)).symm]
    linarith only [hi, (sum_normSq_dirStep b l hψ).1, (sum_normSq_dirStep b l hφ).1]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hp _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ hs) (Submodule.smul_mem _ _ hφ))))

end HarmonicMap
