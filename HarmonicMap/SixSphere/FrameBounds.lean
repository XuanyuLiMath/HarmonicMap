module

public import HarmonicMap.SixSphere.ThetaIdentity

/-!
# Bounds for the lowered array in the singular frame

`main.tex` lines 3166–3240: with `⟨V e_i, V e_j⟩ = x_i δ_ij` the mass `‖Π_{j-1}(V · u_j)‖²` is
bounded by the lowered array, and `∫ |Aᵗ u_j|² / s ≤ x_1 ‖u_j‖²`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The frame identity for `F i β = (V e_i)_β`, from the singular frame. -/
theorem frame_hyp (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∀ i j, ∑ β, (normalizedHarmonic u (e i)) β * (normalizedHarmonic u (e j)) β
      = if i = j then x i else 0 := fun i j => by
  rw [← (normalized_frame hF hs).1 i j, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun β _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- `tensorStep l V G β α = ∑ i, (V e_i)_β • Π_l(ξ_{e_i} G_α)`. -/
theorem tensorStep_frame_expand (l : ℕ) (G : Fin (k + 1) → 𝓛 6) (β α : Fin (k + 1)) :
    tensorStep l (normalizedHarmonic u) G β α
      = ∑ i, (normalizedHarmonic u (e i)) β • dirStep 6 l (e i) (G α) := by
  rw [tensorStep, dirStep_eq_sum e l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_apply_eq_inner_adjoint]

/-- The lowered mass is bounded by the lowered tensor: `d⁻ ≤ 7 T⁻` and
`2 d⁻ ≤ 7 (2 T⁻ - W⁻)`. -/
theorem lowered_frame_bounds (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (l : ℕ) :
    loweredMass u (l + 1) ≤ 7 * loweredTensor u l
      ∧ 2 * loweredMass u (l + 1) ≤ 7 * (2 * loweredTensor u l - loweredWedge u (l + 1)) := by
  set G := componentClass (l + 1) u with hG
  have hA5 := trace_frame_le (𝓗 := 𝓛 6) (ι := Fin 7) (κ := Fin (k + 1))
    (F := fun i β => (normalizedHarmonic u (e i)) β) (x := x)
    (frame_hyp hF hs) (normalized_frame hF hs).2.1
    (fun i α => dirStep 6 l (e i) (G α))
  simp only [← tensorStep_frame_expand l G] at hA5
  have hcard : (Fintype.card (Fin 7) : ℝ) = 7 := by simp
  rw [hcard] at hA5
  have hdiag : (∑ α, tensorStep l (normalizedHarmonic u) G α α)
      = contractStep l (normalizedHarmonic u) G := rfl
  rw [hdiag, ← loweredMass_eq u l] at hA5
  -- lowered wedge relation
  have hlw : loweredWedge u (l + 1)
      = loweredTensor u l
        - ∑ β, ∑ α, ⟪tensorStep l (normalizedHarmonic u) G β α,
            tensorStep l (normalizedHarmonic u) G α β⟫ := by
    have hA6 := sum_inner_wedge
      (fun β α => tensorStep l (normalizedHarmonic u) G β α)
      (fun β α => tensorStep l (normalizedHarmonic u) G β α)
    simp only [real_inner_self_eq_norm_sq] at hA6
    change (∑ p, ‖wedgeStep l (normalizedHarmonic u) G p‖ ^ 2) = _
    simp only [wedgeStep]
    rw [hA6]
    rfl
  have hlt : loweredTensor u l
      = ∑ β, ∑ α, ‖tensorStep l (normalizedHarmonic u) G β α‖ ^ 2 := rfl
  obtain ⟨h1, h2⟩ := hA5
  refine ⟨by rw [hlt]; linarith [h1], ?_⟩
  rw [hlw, hlt]; linarith [h2]

/-- The transpose mass is controlled by the leading axis: `U'_j ≤ X n_j`. -/
theorem transposeMass_le (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (j : ℕ) :
    transposeMass u j ≤ x 0 * degreeMass u j := by
  obtain ⟨hVij, hxnn, -⟩ := normalized_frame hF hs
  have hFhyp := frame_hyp hF hs
  set G := componentClass j u with hG
  rw [transposeMass_eq u hs e j, degreeMass_eq_sum_componentClass u j]
  -- Bessel's inequality for the normalized rows
  have hbessel := bessel_rows (𝓗 := 𝓛 6) (ι := Fin 7) (κ := Fin (k + 1))
    (F := fun i β => (normalizedHarmonic u (e i)) β) (x := x) hFhyp hxnn G
  -- each row norm
  have hrow : ∀ i, ‖∑ α, (normalizedHarmonic u (e i)) α • G α‖ ^ 2
      = x i * ‖∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α‖ ^ 2 := fun i => by
    have hsmul : (∑ α, (normalizedHarmonic u (e i)) α • G α)
        = √(x i) • ∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [smul_smul, sqrt_mul_row hFhyp hxnn i α]
    rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hxnn i)]
  calc (∑ a, ‖∑ α, (normalizedHarmonic u (e a)) α • G α‖ ^ 2)
      = ∑ i, x i * ‖∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => hrow i
    _ ≤ ∑ i, x 0 * ‖∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α‖ ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hF.antitone (Fin.zero_le i)) (sq_nonneg _)
    _ = x 0 * ∑ i, ‖∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ x 0 * ∑ α, ‖G α‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hbessel
          (hxnn 0)

end HarmonicMap
