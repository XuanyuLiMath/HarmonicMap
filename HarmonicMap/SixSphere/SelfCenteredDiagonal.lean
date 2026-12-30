module

public import HarmonicMap.SixSphere.SelfProjection

/-!
# The negative weights in the centered diagonal trial

III.1.14, `main.tex` lines 7967–7980. Use (L) and the quadratic
slice weights for the degree-two term. For its pairing with degree
four, use the upward projection bound (PL).
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem centered_diagonal_sum (f n W ω : Fin 7 → ℝ) (S : Fin 7 → Fin 7 → ℝ)
    {N : ℝ} (hn : N = ∑ α, n α)
    (hf : ∀ α, 11 * f α = (∑ i, W i) * n α + 18 * ∑ i, W i * S i α)
    (hs : ∀ i, 9 * ∑ α, S i α = 2 * N * ω i) :
    11 * (∑ α, f α) = (∑ i, W i) * N + 4 * N * ∑ i, W i * ω i := by
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun α _ => hf α), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← hn, ← Finset.mul_sum, Finset.sum_comm (f := fun α i => W i * S i α)]
  apply congrArg ((∑ i, W i) * N + ·)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  linear_combination 2 * W i * hs i

/-- The quadratic diagonal contribution from the negative weights. -/
theorem self_centered_diagonal {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) {W : Fin 7 → ℝ} (hW : ∑ i, W i ≤ 0.102)
    (hw : ∀ i, W i ≤ 0.026 * x i) :
    let D := sixHarmonics u x
    let A := quadraticOp (fun i => sphereMul 6 (e i)) W
    let φ := fun j α => harmonicProj 6 j fun η => u η α
    12.18 * (∑ α, ⟪A (φ 2 α), φ 2 α⟫) ≤ (0.113 + 0.116 * D.θ) * degreeMass u 2 := by
  intro D A φ
  obtain ⟨ω, hω, -, -, hθ, -, -, hslice, -⟩ := self_quadratic_projection hF hs ht
  let S := fun i α => ‖(sphericalHarmonic 6 1).starProjection
    (sphereMul 6 (e i) (φ 2 α))‖ ^ 2
  have hm := fun i => sphere_harmonicLadder (d := 6) (e.norm_eq_one i)
  have hrow (α : Fin 7) : 11 * ⟪A (φ 2 α), φ 2 α⟫ =
      (∑ i, W i) * ‖φ 2 α‖ ^ 2 + 18 * ∑ i, W i * S i α := by
    have h := inner_quadraticOp_self hm W 1 (φ := φ 2 α) (harmonicProj_mem 6 2 _)
    norm_num at h
    exact h
  have hdiag := centered_diagonal_sum (fun α => ⟪A (φ 2 α), φ 2 α⟫)
    (fun α => ‖φ 2 α‖ ^ 2) W ω S (degreeMass_eq u 2) hrow hslice
  have hbound : ∑ i, W i * ω i ≤ 0.026 * D.θ := by
    unfold D
    rw [hθ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw i) (hω i)
  have hθ0 : 0 ≤ D.θ := by
    unfold D
    rw [hθ]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((frame_weights hF hs).1 i) (hω i)
  have hn : 0 ≤ degreeMass u 2 := by
    rw [degreeMass_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hdiag, hn, mul_nonneg hθ0 hn, mul_le_mul_of_nonneg_right hW hn,
    mul_le_mul_of_nonneg_right hbound hn]

/-- The degree-two to degree-four pairing for weights in the interval of (PL). -/
theorem self_centered_cross (u : 𝔼 → 𝔼) (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {W : Fin 7 → ℝ} (hw : ∀ i, 0 ≤ W i) (hw' : ∀ i, W i ≤ 0.0492) :
    let A := quadraticOp (fun i => sphereMul 6 (e i)) W
    let φ := fun j α => harmonicProj 6 j fun η => u η α
    (∑ α, ⟪A (φ 2 α), φ 4 α⟫) ^ 2 ≤ 0.0492 ^ 2 / 16 * degreeMass u 2 * degreeMass u 4 := by
  intro A φ
  have hm := fun i => sphere_harmonicLadder (d := 6) (e.norm_eq_one i)
  have hup := normSq_quadraticOp_up_le (by decide : 5 ≤ 6) hm (sum_sphereMul_basis e)
    hw hw' (fun _ _ h => hasSum_quadraticOp e W h) 2
  rw [degreeMass_eq, degreeMass_eq]
  refine (sq_sum_inner_quadraticOp_le (H := sphericalHarmonic 6) (j := 4)
    (fun i => sphereMul 6 (e i)) W (φ 2) (ψ := φ 4) (fun α => harmonicProj_mem 6 4 _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  simpa only [sub_zero] using hup (φ 2 α) (harmonicProj_mem 6 2 _)

end HarmonicMap
