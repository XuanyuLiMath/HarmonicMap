module

public import HarmonicMap.Defs.SixSphereComparison
import HarmonicMap.Analysis.LadderNorms
import HarmonicMap.SixSphere.ExteriorDegree
import HarmonicMap.SixSphere.EvenSums

/-!
# Fourth-degree concentration in the centered comparison

III.1.14, `main.tex` lines 7896–7899. At most eight elevenths of the
lowered mass lies on the last axis. Each of the other six axes carries
weight at least `x 5`.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (𝔼 6))

private theorem centered_fourth_component (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6))
    {x : Fin 7 → ℝ} (ha : Antitone x) (hx : ∀ i, 0 ≤ x i)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 4) :
    3 * x 5 / 11 * ‖φ‖ ^ 2 ≤ 13 / 4 * ∑ i, x i * ‖dirStep 6 3 (e i) φ‖ ^ 2 := by
  let n := fun i => ‖dirStep 6 3 (e i) φ‖ ^ 2
  have hlast : n 6 ≤ 32 / 143 * ‖φ‖ ^ 2 := by
    -- Duality with the raising step from degree three, as in (AX1).
    have hq := dirStep_mem 3 (e 6) φ
    have hup := (sphere_harmonicLadder (d := 6) (e.norm_eq_one 6)).up_six_2 hq
      (dirStep_mem 4 (e 6) _) (dirStep_mem 2 (e 6) _) (sphereMul_eq_dirStep_add (l := 2) (e 6) hq).1
    unfold n
    refine HarmonicLadder.sq_le_of_adjoint (by norm_num) ?_ hup
    rw [← real_inner_self_eq_norm_sq, inner_dirStep_left _ _ _ hq, ← sphereMul_symm,
      real_inner_comm, ← inner_dirStep_left _ _ _ hφ, real_inner_comm]
    exact real_inner_le_norm _ _
  have hrest : 12 / 143 * ‖φ‖ ^ 2 ≤ ∑ i ∈ univ.erase 6, n i := by
    have hsum : 13 * ∑ i, n i = 4 * ‖φ‖ ^ 2 := by
      have h := (sum_normSq_dirStep e 3 hφ).1
      push_cast at h
      unfold n
      linarith only [h]
    rw [← sum_erase_add univ n (mem_univ 6)] at hsum
    linarith only [hsum, hlast]
  have hw : x 5 * (∑ i ∈ univ.erase 6, n i) ≤ ∑ i, x i * n i := by
    rw [mul_sum, ← sum_erase_add univ (fun i => x i * n i) (mem_univ 6)]
    refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) (mul_nonneg (hx 6) (sq_nonneg _))
    have hi' : i ≠ 6 := (mem_erase.mp hi).1
    exact mul_le_mul_of_nonneg_right (ha (by omega : i ≤ 5)) (sq_nonneg _)
  change 3 * x 5 / 11 * ‖φ‖ ^ 2 ≤ 13 / 4 * ∑ i, x i * n i
  linarith only [hw, mul_le_mul_of_nonneg_left hrest (hx 5)]

/-- The fourth-degree concentration bound, including zero fourth-degree mass. -/
theorem self_centered_fourth {k : ℕ} {u : (𝔼 6) → 𝔼 k}
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    3 * x 5 / 11 * degreeMass u 4 ≤ D.θ₄ * degreeMass u 4 := by
  intro D
  have hθ : D.θ₄ * degreeMass u 4 = 13 / 4 * loweredTensor u 3 := by
    have hD := (degree_lowered u hs 3).1
    push_cast at hD
    unfold D
    linarith only [hD, (theta_mul u ht x).2]
  have hT : loweredTensor u 3 = ∑ i, x i * ∑ α, ‖dirStep 6 3 (e i) (componentClass 4 u α)‖ ^ 2 := by
    rw [loweredTensor, sum_congr rfl fun β _ => sum_congr rfl fun α _ => by
      rw [tensorStep_frame_expand 3 (componentClass 4 u) β α]]
    exact frame_sum_normSq (frame_hyp hF hs) (fun i α => dirStep 6 3 (e i) (componentClass 4 u α))
  rw [hθ, hT, degreeMass_eq_sum_normSq, mul_sum]
  conv_rhs =>
    arg 2
    simp only [mul_sum]
    rw [sum_comm]
  rw [mul_sum]
  exact sum_le_sum fun α _ => centered_fourth_component e hF.antitone
    (normalized_frame hF hs).2.1 (φ := componentClass 4 u α) (harmonicProj_mem 6 4 _)

end HarmonicMap
