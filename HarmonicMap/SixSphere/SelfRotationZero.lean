module

public import HarmonicMap.SixSphere.SelfRotationMass
public import HarmonicMap.Sphere.DirStepSums
import HarmonicMap.SixSphere.DegreeSums

/-!
# The constant to quadratic term in the rotation estimate

III.1.18, `main.tex` lines 8691–8695. Each off-diagonal column
of the twice-lowered symmetric tensor has squared norm at most
half the total. Retain that column norm before summing the bound.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The squared norm of the twice-lowered harmonic and that of one
off-diagonal column. -/
theorem self_rotation_quadratic (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    let C := fun i h => dirStep 6 0 (e i) (dirStep 6 1 (e h) φ)
    (∑ h, ∑ i, ‖C i h‖ ^ 2) = 2 / 63 * ‖φ‖ ^ 2 ∧
      ∀ h, (∑ i ∈ univ.erase h, ‖C i h‖ ^ 2) ≤ 1 / 63 * ‖φ‖ ^ 2 := by
  intro C
  have hs : (∑ h, ∑ i, ‖C i h‖ ^ 2) = 2 / 63 * ‖φ‖ ^ 2 := by
    have hrow (h) : (∑ i, ‖C i h‖ ^ 2) = 1 / 7 * ‖dirStep 6 1 (e h) φ‖ ^ 2 := by
      have hi := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e h) φ)).1
      push_cast at hi
      unfold C
      linarith only [hi]
    rw [sum_congr rfl fun h _ => hrow h, ← mul_sum]
    have hi := (sum_normSq_dirStep e 1 hφ).1
    push_cast at hi
    linarith only [hi]
  refine ⟨hs, fun h => ?_⟩
  have hr : ∑ i ∈ univ.erase h, ‖C i h‖ ^ 2 ≤ ∑ i ∈ univ.erase h, ∑ k, ‖C k i‖ ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [show C i h = C h i from dirStep_second_comm (e i) (e h) hφ]
    exact single_le_sum (f := fun k => ‖C k i‖ ^ 2) (fun k _ => sq_nonneg _) (mem_univ h)
  rw [← add_sum_erase univ _ (mem_univ h), ← add_sum_erase univ
    (fun i => ‖C i h‖ ^ 2) (mem_univ h)] at hs
  linarith only [hs, hr, sq_nonneg ‖C h h‖]

/-- The constant-to-quadratic term, with the column bound kept separately. -/
theorem self_rotation_zero {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1) :
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 0 i)), P 2 h⟫
    let R := fun i h => dirStep 6 0 (e i) (dirStep 6 1 (e h) (P 2 h))
    let Q := 63 * ∑ h, ∑ i ∈ univ.erase h, ‖R i h‖ ^ 2
    N ^ 2 ≤ ‖sphereAverage u‖ ^ 2 * Q ∧ Q ≤ degreeMass u 2 := by
  intro P N R Q
  have hP (j i) : P j i ∈ sphericalHarmonic 6 j := harmonicProj_mem _ _ _
  have hm (j) : ∑ i, ‖P j i‖ ^ 2 = degreeMass u j := self_rotation_mass hu f j
  constructor
  · have hN : N = Real.sqrt 63 * ∑ i, ∑ h, b i h * ⟪P 0 i, R i h⟫ := by
      unfold N
      apply congrArg (Real.sqrt 63 * ·)
      refine sum_congr rfl fun i _ => sum_congr rfl fun h _ => ?_
      rw [self_rotation_lower_pair _ _ (hP 0 i) (hP 2 h)]
    rw [hN, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)]
    have h := self_rotation_cauchy hb hb' (P 0) R
    rw [hm, (degreeMass_sums hu).2.2.1] at h
    unfold Q
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 63)).trans_eq (by ring)
  · have h := sum_le_sum (s := univ) fun k _ => (self_rotation_quadratic e (hP 2 k)).2 k
    rw [← mul_sum, hm] at h
    unfold Q R
    linarith only [h]

end HarmonicMap
