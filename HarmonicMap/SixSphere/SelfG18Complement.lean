module

public import HarmonicMap.SixSphere.SelfG15QFour
public import HarmonicMap.SixSphere.SelfG15ThetaTwo
import HarmonicMap.SixSphere.SelfRotationZero

/-!
# The complementary quadratic input in (G18)

III.1.26, `main.tex` lines 10235–10240. Apply (TH2) separately to
the symmetric trace-free tensors of the chosen components. Their
weighted masses also give the coefficient in the affine (Q4) bound.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem g_eighteen_weight (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (p : Fin 7 → 𝓛) :
    let N := ∑ α, ‖p α‖ ^ 2
    let W := 9 / 2 * ∑ α, ∑ i, x i * ‖dirStep 6 1 (e i) (p α)‖ ^ 2
    W = W / N * N := by
  intro N W
  by_cases hz : N = 0
  · have hp (α : Fin 7) : p α = 0 :=
      norm_eq_zero.mp ((sum_sq_eq_zero_iff univ (fun i => ‖p i‖)).mp hz α (mem_univ _))
    simp [W, hp]
  · exact (div_mul_cancel₀ W hz).symm

/-- The weighted mass, (TH2) when the mass is nonzero, and the
twice-lowered slice identity for an arbitrary family of quadratics. -/
theorem self_g_eighteen_complement (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {p : Fin 7 → 𝓛} (hp : ∀ α, p α ∈ sphericalHarmonic 6 2)
    {x : Fin 7 → ℝ} (ha : Antitone x) (hs : ∑ i, x i = 7)
    (hl : 0 ≤ x 6) (hl' : x 6 ≤ 0.10) (hv : 0 ≤ spread x - (1 - x 6) ^ 2 / 6)
    (hv' : spread x - (1 - x 6) ^ 2 / 6 ≤ 0.059) :
    let N := ∑ α, ‖p α‖ ^ 2
    let W := 9 / 2 * ∑ α, ∑ i, x i * ‖dirStep 6 1 (e i) (p α)‖ ^ 2
    let θ := W / N
    let v := spread x - (1 - x 6) ^ 2 / 6
    W = θ * N ∧ (N ≠ 0 → 1 / 6 + 0.78 * x 6 - 0.316 * v ≤ θ) ∧
      (∑ α, ∑ c, x c * ∑ d, ‖dirStep 6 0 (e d) (dirStep 6 1 (e c) (p α))‖ ^ 2) =
        2 / 63 * (θ * N) := by
  intro N W θ v
  let C := fun α c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) (p α))
  have hW : W = θ * N := g_eighteen_weight e x p
  have hslice : (∑ α, ∑ c, x c * ∑ d, ‖C α c d‖ ^ 2) = 2 / 63 * (θ * N) := by
    have hrow (α c : Fin 7) : x c * (∑ d, ‖C α c d‖ ^ 2) =
        1 / 7 * (x c * ‖dirStep 6 1 (e c) (p α)‖ ^ 2) := by
      have h := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e c) (p α))).1
      norm_num at h
      unfold C
      rw [← h]
      ring
    rw [← hW]
    simp only [hrow, ← Finset.mul_sum]
    unfold W
    ring
  refine ⟨hW, fun hN => ?_, hslice⟩
  have hn : 0 < N := lt_of_le_of_ne (sum_nonneg fun α _ => sq_nonneg ‖p α‖) hN.symm
  have hmass : 2 / 63 * N = ∑ α, ∑ c, ∑ d, ‖C α c d‖ ^ 2 := by
    unfold N
    rw [Finset.mul_sum]
    exact sum_congr rfl fun α _ => (self_rotation_quadratic e (hp α)).1.symm
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0 : ℝ) < 2 / 63) hn)
  rw [mul_left_comm θ, ← hslice, hmass, Finset.mul_sum]
  refine sum_le_sum fun α _ => ?_
  exact self_trace_rayleigh ha (self_g_fifteen_theta_two_reciprocal hs hl hl' hv hv')
    (C α) (fun c d => dirStep_second_comm (e d) (e c) (hp α)) (sum_dirStep_second e (hp α))

/-- The (Q4) raising estimate on any collection of degree-two components. -/
theorem self_g_eighteen_complement_q_four (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {p : Fin 7 → 𝓛} (hp : ∀ α, p α ∈ sphericalHarmonic 6 2) {x z : Fin 7 → ℝ}
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 2 ∧ z i ≤ 1.023 * x i)
    (hs : ∑ i, z i = 7) (hd : spread z ≤ 0.234) :
    let N := ∑ α, ‖p α‖ ^ 2
    let W := 9 / 2 * ∑ α, ∑ i, x i * ‖dirStep 6 1 (e i) (p α)‖ ^ 2
    let θ := W / N
    (∑ α, ‖(sphericalHarmonic 6 4).starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - z i) (p α))‖ ^ 2) ≤
        N * (0.059 + 0.140 * θ) := by
  intro N W θ
  have hW : W = θ * N := g_eighteen_weight e x p
  calc
    _ ≤ ∑ α, (0.059 * ‖p α‖ ^ 2 +
        0.140 * (9 / 2 * ∑ i, x i * ‖dirStep 6 1 (e i) (p α)‖ ^ 2)) := by
      refine sum_le_sum fun α _ => ?_
      exact self_g_fifteen_q_four_ladder (fun i => sphere_harmonicLadder (e.norm_eq_one i))
        (sum_sphereMul_basis e) hz hs hd (hp α) (hasSum_quadraticOp e _ (hp α))
    _ = 0.059 * N + 0.140 * W := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [hW]; ring

end HarmonicMap
