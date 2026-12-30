module

public import HarmonicMap.Defs.DirStep
public import HarmonicMap.Defs.QuadraticOp
import HarmonicMap.Sphere.QuadraticEnergy

/-!
# Raising a mixed quadratic to degree four

III.1.26, `main.tex` lines 10191–10205. The two nonzero downward steps have
equal mass, which determines both weighted sums in the ladder identity.
Completing a square in degree two then bounds the degree-four component.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem edge_ladder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : ℕ → Submodule ℝ E} [∀ j, (H j).HasOrthogonalProjection]
    {M : Fin 7 → E →L[ℝ] E} (hm : ∀ k, HarmonicLadder 6 H (M k))
    (hsum : ∀ ψ, ∑ k, M k (M k ψ) = ψ) {i j : Fin 7} (hne : i ≠ j)
    {φ : E} (hφ : φ ∈ H 2)
    (h : ∀ k, k ≠ i → k ≠ j → (H 1).starProjection (M k φ) = 0)
    (h' : ‖(H 1).starProjection (M i φ)‖ ^ 2 = ‖(H 1).starProjection (M j φ)‖ ^ 2)
    (c : Fin 7 → ℝ) (hc : ∑ k, c k = 0) (hc' : ∑ k, c k ^ 2 ≤ 1.638)
    (h₀ : (H 0).starProjection (quadraticOp M c φ) = 0)
    (hE : HasSum (fun k => (sphericalEigenvalue 6 k - sphericalEigenvalue 6 2 + 4) *
      ‖(H k).starProjection (quadraticOp M c φ)‖ ^ 2)
      (4 * ∑ k, c k ^ 2 * ‖M k φ‖ ^ 2)) :
    ‖(H 4).starProjection (quadraticOp M c φ)‖ ^ 2 ≤
      (2 * 1.638 / 143 + (16 / 143 - 8 / 121) * (c i ^ 2 + c j ^ 2) / 2 +
        (8 / 143 - 8 / 121) * c i * c j) * ‖φ‖ ^ 2 := by
  have hpair (w : Fin 7 → ℝ) :
      (∑ k, w k * ‖(H 1).starProjection (M k φ)‖ ^ 2) =
        (w i + w j) * ‖(H 1).starProjection (M j φ)‖ ^ 2 := by
    rw [← sum_subset (subset_univ ({i, j} : Finset (Fin 7))) (fun k _ hk => by
      simp only [mem_insert, mem_singleton, not_or] at hk
      simp [h k hk.1 hk.2]), sum_insert (by simp [hne]), sum_singleton, h', add_mul]
  have hS := sum_normSq_step hm hsum (by simp) 1 hφ
  have h₁ := hpair (fun _ => 1)
  simp only [one_mul] at h₁
  rw [h₁] at hS
  norm_num at hS
  have hmass : ‖(H 1).starProjection (M j φ)‖ ^ 2 = ‖φ‖ ^ 2 / 9 := by
    linarith only [hS]
  have hT : 11 * (∑ k, c k ^ 2 * ‖M k φ‖ ^ 2) ≤
      (1.638 + 2 * (c i ^ 2 + c j ^ 2)) * ‖φ‖ ^ 2 := by
    calc
      _ = (∑ k, c k ^ 2) * ‖φ‖ ^ 2 +
          18 * ∑ k, c k ^ 2 * ‖(H 1).starProjection (M k φ)‖ ^ 2 := by
        rw [Finset.mul_sum, sum_mul, Finset.mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        have hk := (hm k).normSq_map 1 hφ
        norm_num at hk
        linear_combination c k ^ 2 * hk
      _ ≤ _ := by
        rw [hpair, hmass]
        linarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖φ‖)]
  have hM := inner_quadraticOp_self hm c 1 hφ
  rw [hc, hpair, hmass] at hM
  norm_num at hM
  have hinner : ⟪quadraticOp M c φ, φ⟫ = (2 / 11 * (c i + c j)) * ‖φ‖ ^ 2 := by
    linarith only [hM]
  have hB := sq_nonneg ‖(H 2).starProjection (quadraticOp M c φ) -
    (2 / 11 * (c i + c j)) • φ‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_comm, inner_starProjection_of_mem hφ, real_inner_comm, hinner] at hB
  have hA := quadraticOp_energy_succ hm 0 hφ hE
  rw [h₀] at hA
  norm_num at hA
  linarith only [hA, hB, hT]

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The degree-four raising bound on a single mixed component with indices
`i.castSucc` and `Fin.last 6` in the orthonormal frame. -/
theorem self_g_eighteen_edge (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6)
    {φ : Lp ℝ 2 (sphereMeasure 𝔼)} (hφ : φ ∈ sphericalHarmonic 6 2)
    (h : ∀ k, k ≠ i.castSucc → k ≠ Fin.last 6 → dirStep 6 1 (e k) φ = 0)
    (h' : ‖dirStep 6 1 (e i.castSucc) φ‖ ^ 2 = ‖dirStep 6 1 (e (Fin.last 6)) φ‖ ^ 2)
    (c : Fin 7 → ℝ) (hc : ∑ k, c k = 0) (hc' : ∑ k, c k ^ 2 ≤ 1.638)
    (h₀ : (sphericalHarmonic 6 0).starProjection
      (quadraticOp (fun k => sphereMul 6 (e k)) c φ) = 0) :
    let Q := quadraticOp (fun k => sphereMul 6 (e k)) c
    let d := c i.castSucc
    let m := c (Fin.last 6)
    ‖(sphericalHarmonic 6 4).starProjection (Q φ)‖ ^ 2 ≤
      (2 * 1.638 / 143 + (16 / 143 - 8 / 121) * (d ^ 2 + m ^ 2) / 2 +
        (8 / 143 - 8 / 121) * d * m) * ‖φ‖ ^ 2 :=
  edge_ladder (fun k => sphere_harmonicLadder (e.norm_eq_one k)) (sum_sphereMul_basis e)
    (Fin.castSucc_lt_last i).ne hφ h h' c hc hc' h₀ (hasSum_quadraticOp e c hφ)

end HarmonicMap
