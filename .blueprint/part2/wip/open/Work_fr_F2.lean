module

public import P2.Work_fr_F1

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- **(F2)** The inner product of two diagonal fields in the singular frame. -/
theorem inner_normalizedHarmonic_sourceDiag {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (m n : Fin 7 → ℝ) (ξ : 𝔼 6) :
    ⟪normalizedHarmonic u (sourceDiag e m ξ), normalizedHarmonic u (sourceDiag e n ξ)⟫
      = ∑ i, m i * n i * (x i * ⟪ξ, e i⟫ ^ 2) := by
  obtain ⟨hVij, _, _⟩ := normalized_frame hF hs
  rw [normalizedHarmonic_sourceDiag, normalizedHarmonic_sourceDiag, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_right, hVij, if_pos rfl, real_inner_comm (e i) ξ]; ring
  · intro j _ hj
    rw [real_inner_smul_right, hVij, if_neg (Ne.symm hj), mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **(F2)** `|V ξ|² ≤ x₁` on the sphere. -/
theorem normSq_normalizedHarmonic_le_sphere {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) : ‖normalizedHarmonic u ξ‖ ^ 2 ≤ x 0 := by
  have := normSq_normalizedHarmonic_le hF hs ξ
  rwa [mem_sphere_zero_iff_norm.mp hξ, one_pow, mul_one] at this

/-- `‖V e_i‖² = x_i`. -/
theorem normSq_normalizedHarmonic_basis {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (i : Fin 7) :
    ‖normalizedHarmonic u (e i)‖ ^ 2 = x i := by
  obtain ⟨hVij, _, _⟩ := normalized_frame hF hs
  rw [← real_inner_self_eq_norm_sq, hVij, if_pos rfl]

/-- **(F2)** `∑ ‖(aA+Z) e_i / √s‖² = 7 a² + T_p` when `∑ x_i p_i = 0`. -/
theorem sum_normSq_rotMap_basis {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (T : TestCoeffs)
    (hp : ∑ i, x i * T.p i = 0) :
    ∑ i, ‖rotMap u e T (e i)‖ ^ 2 = 7 * T.a ^ 2 + T.correction x := by
  obtain ⟨_, _, hsum⟩ := normalized_frame hF hs
  have hcol : ∀ i, ‖rotMap u e T (e i)‖ ^ 2 = (T.a + T.p i) ^ 2 * x i := fun i => by
    rw [rotMap_eq, add_apply, smul_apply, corrMap_apply_basis, ← add_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, normSq_normalizedHarmonic_basis hF hs]
  rw [Finset.sum_congr rfl fun i _ => hcol i]
  have : ∀ i, (T.a + T.p i) ^ 2 * x i = T.a ^ 2 * x i + 2 * T.a * (x i * T.p i) + x i * T.p i ^ 2 :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsum, ← Finset.mul_sum, hp, mul_zero, add_zero]
  rw [TestCoeffs.correction]; ring

/-- **(F2)** `∫ ‖V_Z ξ‖² = T_p / 7`. -/
theorem integral_normSq_corrMap {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (T : TestCoeffs) :
    ∫ ξ, ‖corrMap u e T ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = T.correction x / 7 := by
  rw [integral_normSq_clm (d := 6) (corrMap u e T) e]
  have hcol : ∀ i, ‖corrMap u e T (e i)‖ ^ 2 = x i * T.p i ^ 2 := fun i => by
    rw [corrMap_apply_basis, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      normSq_normalizedHarmonic_basis hF hs]; ring
  rw [Finset.sum_congr rfl fun i _ => hcol i, TestCoeffs.correction]
  push_cast; ring

end HarmonicMap
