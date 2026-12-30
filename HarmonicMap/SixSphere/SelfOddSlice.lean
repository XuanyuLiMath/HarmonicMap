module

public import HarmonicMap.SixSphere.SelfREWeight
public import HarmonicMap.Sphere.DirStepSums
import HarmonicMap.Analysis.QuadraticLadder

/-!
# Lowered slices of a cubic

III.3B.1, `main.tex` lines 12163–12193. Three successive lowering
steps express a round cubic as a symmetric trace-free tensor.
The diagonal form of Ξ₀ is a weighted sum of the slice norms.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Symmetry and the trace relations of the three lowered indices. -/
theorem self_odd_symmetry (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 3) :
    let F := fun i j k => dirStep 6 0 (e k) (dirStep 6 1 (e j) (dirStep 6 2 (e i) φ))
    (∀ i j k, F i j k = F j i k) ∧ (∀ i j k, F i j k = F i k j) ∧
      ∀ i, ∑ j, F i j j = 0 := by
  intro F
  refine ⟨fun i j k => ?_, fun i j k => ?_, fun i => ?_⟩
  · exact congrArg (dirStep 6 0 (e k)) (dirStep_second_comm (l := 1) _ _ hφ)
  · exact dirStep_second_comm (l := 0) _ _ (dirStep_mem 2 _ φ)
  · exact sum_dirStep_second e (l := 0) (dirStep_mem 2 _ φ)

private theorem odd_slice_two (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {ψ : 𝓛}
    (hψ : ψ ∈ sphericalHarmonic 6 2) :
    (∑ j, ∑ k, ‖dirStep 6 0 (e k) (dirStep 6 1 (e j) ψ)‖ ^ 2) = 2 / 63 * ‖ψ‖ ^ 2 := by
  have ht (j) : (∑ k, ‖dirStep 6 0 (e k) (dirStep 6 1 (e j) ψ)‖ ^ 2) =
      1 / 7 * ‖dirStep 6 1 (e j) ψ‖ ^ 2 := by
    have h := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e j) ψ)).1
    push_cast at h
    linarith only [h]
  simp only [ht, ← mul_sum]
  have h := (sum_normSq_dirStep e 1 hψ).1
  push_cast at h
  linarith only [h]

/-- Squared mass and the diagonal form for trace-free weights, in slice units. -/
theorem self_odd_slice (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 3) {w : Fin 7 → ℝ} (hw : ∑ i, w i = 0) :
    let F := fun i j k => dirStep 6 0 (e k) (dirStep 6 1 (e j) (dirStep 6 2 (e i) φ))
    let S := fun i => ∑ j, ∑ k, ‖F i j k‖ ^ 2
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) w
    (∑ i, S i) = 2 / 231 * ‖φ‖ ^ 2 ∧
      13 * (2 / 231 * ⟪Q φ, φ⟫) = 6 * ∑ i, w i * S i := by
  intro F S Q
  have he (i) : S i = 2 / 63 * ‖dirStep 6 2 (e i) φ‖ ^ 2 :=
    odd_slice_two e (dirStep_mem 2 _ φ)
  constructor
  · have h := (sum_normSq_dirStep e 2 hφ).1
    push_cast at h
    simp only [he, ← mul_sum]
    linarith only [h]
  · have h := inner_quadraticOp_self (d := 6)
      (fun i => sphere_harmonicLadder (d := 6) (e := e i) (e.orthonormal.norm_eq_one i)) w 2 hφ
    push_cast at h
    have hz : (∑ i, w i) * ‖φ‖ ^ 2 = 0 := by rw [hw, zero_mul]
    have hu : 13 * ⟪Q φ, φ⟫ = 22 * ∑ i, w i * ‖dirStep 6 2 (e i) φ‖ ^ 2 := by
      unfold Q
      simp only [dirStep, ContinuousLinearMap.comp_apply]
      linarith only [h, hz]
    have hs (i) : w i * S i = 2 / 63 * (w i * ‖dirStep 6 2 (e i) φ‖ ^ 2) := by
      rw [he, mul_left_comm]
    simp only [hs, ← mul_sum]
    linarith only [hu]

end HarmonicMap
