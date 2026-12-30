module

public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.Sphere.QuadraticEnergy

/-!
# The constant mode of the negative weights

In `main.tex` III.1.14 the mean to degree two pairing depends only on
the centered weights. Apply the low-degree energy identity at degree
zero and discard its nonnegative constant projection.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 7)))

private theorem centered_zero_norm (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {v : 𝓛} (hv : v ∈ sphericalHarmonic 6 0) (i : Fin 7) :
    ‖sphereMul 6 (e i) v‖ ^ 2 = ‖v‖ ^ 2 / 7 := by
  have h := ((sphere_harmonicLadder (d := 6) (e.norm_eq_one i)).zero v hv).2
  push_cast at h
  linarith only [h]

private theorem centered_zero_projection (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (c : Fin 7 → ℝ) {v : 𝓛} (hv : v ∈ sphericalHarmonic 6 0) :
    ‖(sphericalHarmonic 6 2).starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) c v)‖ ^ 2 ≤
      2 / 63 * (∑ i, c i ^ 2) * ‖v‖ ^ 2 := by
  have hL := fun i => sphere_harmonicLadder (d := 6) (e.norm_eq_one i)
  have h := quadraticOp_energy_low hL (by norm_num : 0 < 2) hv (hasSum_quadraticOp e c hv)
  simp only [centered_zero_norm e hv, ← Finset.sum_mul] at h
  norm_num at h
  linarith only [h, sq_nonneg ‖(sphericalHarmonic 6 0).starProjection
    (quadraticOp (fun i => sphereMul 6 (e i)) c v)‖]

private theorem centered_zero_weights {W : Fin 7 → ℝ} (hW : ∑ i, W i ≤ 0.102)
    (hw : ∀ i, 0 ≤ W i) (hw' : ∀ i, W i ≤ 0.0492) :
    ∑ i, (W i - (∑ k, W k) / 7) ^ 2 ≤ 0.0492 * 0.102 - 0.102 ^ 2 / 7 := by
  have hsq : ∑ i, W i ^ 2 ≤ 0.0492 * ∑ i, W i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hw' i) (hw i)
  have he (i) : (W i - (∑ k, W k) / 7) ^ 2 =
      W i ^ 2 - (2 * (∑ k, W k) / 7) * W i + ((∑ k, W k) / 7) ^ 2 := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [hsq, hW, sq_nonneg (0.102 - ∑ i, W i)]

private theorem centered_zero_diagonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {W : Fin 7 → ℝ} (hW : ∑ i, W i ≤ 0.102) {v : 𝓛}
    (hv : v ∈ sphericalHarmonic 6 0) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) W v, v⟫ ≤ 0.102 / 7 * ‖v‖ ^ 2 := by
  have hL := fun i => sphere_harmonicLadder (d := 6) (e.norm_eq_one i)
  rw [inner_quadraticOp hL]
  simp only [real_inner_self_eq_norm_sq, centered_zero_norm e hv, ← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right hW (sq_nonneg ‖v‖)]

private theorem centered_zero_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (W : Fin 7 → ℝ) {v w : 𝓛} (hv : v ∈ sphericalHarmonic 6 0)
    (hw : w ∈ sphericalHarmonic 6 2) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) W v, w⟫ =
      ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => W i - (∑ k, W k) / 7) v, w⟫ := by
  have ho : ⟪v, w⟫ = 0 :=
    (sphere_harmonicLadder (d := 6) (e.norm_eq_one 0)).orthogonal
      0 2 (by norm_num) _ hv _ hw
  simp only [quadraticOp_apply, sub_smul, Finset.sum_sub_distrib,
    ← Finset.smul_sum, sum_sphereMul_basis e, inner_sub_left, real_inner_smul_left,
    ho, mul_zero, sub_zero]

/-- The diagonal constant term and the squared pairing with the quadratic
harmonic for the negative weights in (J4). -/
theorem self_centered_zero (u : 𝔼 → 𝔼) (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {W : Fin 7 → ℝ} (hW : ∑ i, W i ≤ 0.102) (hw : ∀ i, 0 ≤ W i)
    (hw' : ∀ i, W i ≤ 0.0492) :
    let A := quadraticOp (fun i => sphereMul 6 (e i)) W
    let φ := fun j α => harmonicProj 6 j fun η => u η α
    (∑ α, ⟪A (φ 0 α), φ 0 α⟫) ≤ 0.102 / 7 * degreeMass u 0 ∧
      (∑ α, ⟪A (φ 0 α), φ 2 α⟫) ^ 2 ≤
        (2 / 63 * (0.0492 * 0.102 - 0.102 ^ 2 / 7)) * degreeMass u 0 * degreeMass u 2 := by
  intro A φ
  have hφ (j : ℕ) (α : Fin 7) : φ j α ∈ sphericalHarmonic 6 j := harmonicProj_mem 6 j _
  have hd (j : ℕ) : degreeMass u j = ∑ α, ‖φ j α‖ ^ 2 := degreeMass_eq u j
  constructor
  · rw [hd, Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => centered_zero_diagonal e hW (hφ 0 α)
  let c := fun i => W i - (∑ k, W k) / 7
  let B := quadraticOp (fun i => sphereMul 6 (e i)) c
  have hpair (α : Fin 7) : ⟪A (φ 0 α), φ 2 α⟫ = ⟪B (φ 0 α), φ 2 α⟫ :=
    centered_zero_pair e W (hφ 0 α) (hφ 2 α)
  rw [Finset.sum_congr rfl (fun α _ => hpair α), hd 0, hd 2]
  refine (sq_sum_inner_quadraticOp_le (H := sphericalHarmonic 6) (j := 2)
    (fun i => sphereMul 6 (e i)) c (φ 0) (ψ := φ 2) (hφ 2)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => (centered_zero_projection e c (hφ 0 α)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (centered_zero_weights hW hw hw') (by norm_num)) (sq_nonneg _)

end HarmonicMap
