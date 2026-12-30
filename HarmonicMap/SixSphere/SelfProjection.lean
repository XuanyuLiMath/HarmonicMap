module

public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.SixSphere.SelfQuadraticMoment
public import HarmonicMap.SixSphere.SpreadBasic

/-!
# III.1.4. The quadratic moment and projection onto degree four

The ladder realizes the slice weights in (Q) through the downward projection in (L).
For (Q4) use the three-degree energy identity as in Part II, retaining the two estimates
for the constant projection and the full square from the quadratic projection.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

private theorem normalized_slices (S : Fin 7 → ℝ) (hS : ∀ i, 0 ≤ S i) :
    ∃ ω : Fin 7 → ℝ, (∀ i, 0 ≤ ω i) ∧
      ((∑ i, S i) ≠ 0 → ∑ i, ω i = 1) ∧
      ((∑ i, S i) = 0 → ∀ i, ω i = 0) ∧
      (∀ i, S i = (∑ k, S k) * ω i) := by
  refine ⟨fun i => S i / ∑ k, S k, fun i =>
    div_nonneg (hS i) (Finset.sum_nonneg fun k _ => hS k), ?_, ?_, ?_⟩
  · intro h
    rw [← Finset.sum_div, div_self h]
  · intro h i
    simp only [h, div_zero]
  · intro i
    by_cases h : ∑ k, S k = 0
    · rw [h, zero_mul]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hS k)).mp h i (Finset.mem_univ i)
    · rw [mul_div_cancel₀ _ h]

section Ladder

variable {𝓗 κ : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [Fintype κ]
  {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection]
  {m : Fin 7 → 𝓗 →L[ℝ] 𝓗}

private theorem ladder_slices (hm : ∀ i, HarmonicLadder 6 H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) (hx7 : ∑ i, x i = 7)
    (l : ℕ) {φ : κ → 𝓗} (hφ : ∀ α, φ α ∈ H (l + 1)) {n M : ℝ}
    (hn : n = ∑ α, ‖φ α‖ ^ 2)
    (hM : M = ∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫) :
    ∃ ω : Fin 7 → ℝ, (∀ i, 0 ≤ ω i) ∧ (n ≠ 0 → ∑ i, ω i = 1) ∧
      (n = 0 → ∀ i, ω i = 0) ∧
      (∀ i, (2 * (l : ℝ) + 7) * ∑ α, ‖(H l).starProjection (m i (φ α))‖ ^ 2 =
        (l + 1 : ℝ) * n * ω i) ∧
      (2 * (l : ℝ) + 9) * M = 2 * ((l : ℝ) + 1) * n * ∑ i, (1 - x i) * ω i := by
  let S := fun i => ∑ α, ‖(H l).starProjection (m i (φ α))‖ ^ 2
  have hs : (2 * (l : ℝ) + 7) * ∑ i, S i = ((l : ℝ) + 1) * n := by
    unfold S
    rw [hn, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := sum_normSq_step hm hsum (by simp) l (hφ α)
    push_cast at h
    linear_combination h
  have hz : (∑ i, S i) = 0 ↔ n = 0 := by
    constructor
    · intro h
      rw [h, mul_zero] at hs
      exact (mul_eq_zero.mp hs.symm).resolve_left (by positivity)
    · intro h
      rw [h, mul_zero] at hs
      exact (mul_eq_zero.mp hs).resolve_left (by positivity)
  obtain ⟨ω, hω, h1, h0, hw⟩ := normalized_slices S fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsw : ∀ i, (2 * (l : ℝ) + 7) * S i = ((l : ℝ) + 1) * n * ω i := fun i => by
    rw [← hs, mul_assoc, ← hw i]
  refine ⟨ω, hω, fun h => h1 (mt hz.mp h), fun h => h0 (hz.mpr h), hsw, ?_⟩
  have hc : ∑ i, (1 - x i) = 0 := by rw [Finset.sum_sub_distrib, hx7]; simp
  have he : (2 * (l : ℝ) + 9) * M =
      (4 * (l : ℝ) + 14) * ∑ i, (1 - x i) * S i := by
    have hr : (∑ i, (1 - x i) * S i) = ∑ α, ∑ i,
        (1 - x i) * ‖(H l).starProjection (m i (φ α))‖ ^ 2 := by
      simp only [S, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hM, hr, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := inner_quadraticOp_self hm (fun i => 1 - x i) l (hφ α)
    rw [hc] at h
    push_cast at h
    linear_combination h
  rw [he, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination 2 * (1 - x i) * hsw i

private theorem ladder_slice_cap (hm : ∀ i, HarmonicLadder 6 H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) (hcomm : ∀ i k φ, m i (m k φ) = m k (m i φ))
    {o : 𝓗} (ho : o ∈ H 0) (h1 : ∀ χ, ‖(H 1).starProjection χ‖ ^ 2 = 7 * ∑ k, ⟪χ, m k o⟫ ^ 2)
    {φ : 𝓗} (hφ : φ ∈ H 2) (i : Fin 7) :
    9 * ‖(H 1).starProjection (m i φ)‖ ^ 2 ≤ 2 * ‖φ‖ ^ 2 * (6 / 7) := by
  let c : Fin 7 → ℝ := fun k => (if i = k then 7 else 0) - 1
  have hc : ∑ k, c k = 0 := by simp [c, Finset.sum_sub_distrib]
  have hc2 : ∑ k, c k ^ 2 = 42 := by
    have hp : ∀ k, c k ^ 2 = (if i = k then 35 else 0) + 1 := fun k => by
      unfold c
      split <;> norm_num
    norm_num [hp, Finset.sum_add_distrib]
  have h := sum_weight_normSq_step_le hm hsum hcomm ho h1 hφ hc
    (by norm_num : (0 : ℝ) ≤ 5) (by rw [hc2]; norm_num)
  simp only [c, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  have hs := sum_normSq_step hm hsum (by simp) 1 hφ
  norm_num at hs
  linarith only [h, hs]

private theorem ladder_constant_le_spread (hm : ∀ i, HarmonicLadder 6 H (m i))
    (hE : ∀ φ ∈ H 0, HasSum (fun i => (sphericalEigenvalue 6 i - sphericalEigenvalue 6 0 + 4)
      * ‖(H i).starProjection (quadraticOp m (fun i => 1 - x i) φ)‖ ^ 2)
      (4 * ∑ k, (1 - x k) ^ 2 * ‖m k φ‖ ^ 2))
    {φ : 𝓗} (hφ : φ ∈ H 2) :
    ‖(H 0).starProjection (quadraticOp m (fun i => 1 - x i) φ)‖ ^ 2
      ≤ 2 / 9 * spread x * ‖φ‖ ^ 2 := by
  let T := quadraticOp m (fun i => 1 - x i)
  obtain ⟨r, hrdef⟩ : ∃ r, r = (H 0).starProjection (T φ) := ⟨_, rfl⟩
  have hr : r ∈ H 0 := hrdef ▸ Submodule.starProjection_apply_mem _ _
  have hadj : ‖r‖ ^ 2 ≤ ‖φ‖ * ‖(H 2).starProjection (T r)‖ := by
    have he : ‖r‖ ^ 2 = ⟪φ, (H 2).starProjection (T r)⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 2 [hrdef]
      unfold T
      rw [inner_starProjection_of_mem hr, ← quadraticOp_symm hm, real_inner_comm,
        inner_starProjection_of_mem hφ]
    rw [he]
    exact real_inner_le_norm _ _
  have hsum : ∑ i, (1 - x i) ^ 2 * ‖m i r‖ ^ 2 = spread x * ‖r‖ ^ 2 := by
    rw [spread, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := ((hm i).zero r hr).2
    push_cast at h
    linear_combination (1 - x i) ^ 2 / 7 * h
  change ‖(H 0).starProjection (T φ)‖ ^ 2 ≤ _
  rw [← hrdef]
  apply HarmonicLadder.sq_le_of_adjoint (mul_nonneg (by norm_num) (spread_nonneg x)) hadj
  have h := quadraticOp_energy_low hm (by norm_num : (0 : ℕ) < 2) hr (hE r hr)
  rw [hsum] at h
  norm_num at h
  unfold T
  linarith only [h, sq_nonneg ‖(H 0).starProjection (quadraticOp m (fun i => 1 - x i) r)‖]

private theorem projection_scalar {A B C M T U d θ n : ℝ}
    (hn : 0 ≤ n) (hd : 0 ≤ d) (hu : 0 ≤ U) (hθ : 0 ≤ θ)
    (h1 : 13 * A + 2 * B = 5 * C + 2 * T)
    (hT : 11 * T = 7 * d * n + 18 * (2 / 9 * n * U))
    (hCd : C ≤ 2 / 9 * d * n) (hCθ : C ≤ 2 / 9 * n * θ)
    (hB : ∀ μ : ℝ, 2 * μ * M - μ ^ 2 * n ≤ B) (hM : 11 * M = 4 * (1 - θ) * n) :
    A ≤ n * (0.098 * d + 0.106 * min d θ + 0.056 * U - 0.020 * (1 - θ) ^ 2) := by
  have hC : C ≤ 2 / 9 * n * min d θ := by
    rcases le_total d θ with h | h
    · rw [min_eq_left h]
      linarith only [hCd]
    · rw [min_eq_right h]
      exact hCθ
  have hm : M = 4 / 11 * (1 - θ) * n := by linarith only [hM]
  have hb := hB (4 / 11 * (1 - θ))
  rw [hm] at hb
  linarith only [h1, hT, hC, hb, mul_nonneg hn hd, mul_nonneg hn hu,
    mul_nonneg hn (le_min hd hθ), mul_nonneg hn (sq_nonneg (1 - θ))]

private theorem ladder_projection_four (hm : ∀ i, HarmonicLadder 6 H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) (hx0 : ∀ i, 0 ≤ x i) (hx7 : ∑ i, x i = 7)
    (hE : ∀ j, ∀ φ ∈ H j, HasSum (fun i => (sphericalEigenvalue 6 i - sphericalEigenvalue 6 j + 4)
      * ‖(H i).starProjection (quadraticOp m (fun i => 1 - x i) φ)‖ ^ 2)
      (4 * ∑ k, (1 - x k) ^ 2 * ‖m k φ‖ ^ 2))
    {φ : κ → 𝓗} (hφ : ∀ α, φ α ∈ H 2) {ω : Fin 7 → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hw : ∀ i, 9 * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 =
      2 * (∑ α, ‖φ α‖ ^ 2) * ω i)
    (hM : 11 * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫)
      = 4 * (1 - ∑ i, x i * ω i) * ∑ α, ‖φ α‖ ^ 2) :
    (∑ α, ‖(H 4).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
      ≤ (∑ α, ‖φ α‖ ^ 2) * (0.098 * spread x + 0.106 * min (spread x) (∑ i, x i * ω i)
        + 0.056 * (∑ i, (1 - x i) ^ 2 * ω i) - 0.020 * (1 - ∑ i, x i * ω i) ^ 2) := by
  -- As in sum_normSq_degree_four_le, sum the three-degree identity and complete a square.
  have hn0 : 0 ≤ ∑ α, ‖φ α‖ ^ 2 := Finset.sum_nonneg fun α _ => sq_nonneg _
  have hcsum : ∑ i, (1 - x i) = 0 := by
    rw [Finset.sum_sub_distrib, hx7, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hc1le : ∀ i, 1 - x i ≤ 1 := fun i => by linarith [hx0 i]
  -- (I) identity (**) with l = 0
  have h1 : 13 * (∑ α, ‖(H 4).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
      + 2 * (∑ α, ‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
      = 5 * (∑ α, ‖(H 0).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
        + 2 * ∑ α, ∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hq := quadraticOp_energy_succ hm 0 (hφ α) (hE 2 (φ α) (hφ α))
    norm_num at hq
    linarith only [hq]
  -- (II) the ladder identity at degree 3, summed
  have hT : 11 * (∑ α, ∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2)
      = 7 * ((∑ i, (x i - 1) ^ 2) / 7) * (∑ α, ‖φ α‖ ^ 2)
        + 18 * ∑ i, (1 - x i) ^ 2 * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
    have per : ∀ α, 11 * (∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2)
        = (∑ k, (1 - x k) ^ 2) * ‖φ α‖ ^ 2
          + 18 * ∑ k, (1 - x k) ^ 2 * ‖(H 1).starProjection (m k (φ α))‖ ^ 2 := fun α => by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hq := (hm k).normSq_map 1 (hφ α)
      norm_num at hq
      linear_combination (1 - x k) ^ 2 * hq
    have h18 : ∑ α, ∑ k, (1 - x k) ^ 2 * ‖(H 1).starProjection (m k (φ α))‖ ^ 2
        = ∑ i, (1 - x i) ^ 2 * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    calc 11 * (∑ α, ∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2)
        = ∑ α, (11 * ∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2) := by rw [Finset.mul_sum]
      _ = ∑ α, ((∑ k, (1 - x k) ^ 2) * ‖φ α‖ ^ 2
          + 18 * ∑ k, (1 - x k) ^ 2 * ‖(H 1).starProjection (m k (φ α))‖ ^ 2) :=
          Finset.sum_congr rfl fun α _ => per α
      _ = (∑ k, (1 - x k) ^ 2) * (∑ α, ‖φ α‖ ^ 2)
          + 18 * ∑ α, ∑ k, (1 - x k) ^ 2 * ‖(H 1).starProjection (m k (φ α))‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 7 * ((∑ i, (x i - 1) ^ 2) / 7) * (∑ α, ‖φ α‖ ^ 2)
          + 18 * ∑ i, (1 - x i) ^ 2 * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
          rw [h18, show (∑ k, (1 - x k) ^ 2) = ∑ i, (x i - 1) ^ 2 from
            Finset.sum_congr rfl fun i _ => by ring]
          ring
  -- (hC) the degree-zero projection bound, summed
  have hC : (∑ α, ‖(H 0).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
      ≤ ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
    have perC : ∀ α, ‖(H 0).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2
        ≤ ∑ i, x i * ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := fun α =>
      (normSq_quadraticOp_zero_le hm hsum (by rw [Fintype.card_fin]) hcsum hc1le (hφ α)).trans_eq
        (Finset.sum_congr rfl fun i _ => by ring)
    refine (Finset.sum_le_sum fun α _ => perC α).trans_eq ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  -- (hB) the completion of a square at degree two, summed
  have hB : ∀ μ : ℝ, 2 * μ * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫)
      - μ ^ 2 * (∑ α, ‖φ α‖ ^ 2)
      ≤ ∑ α, ‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2 := fun μ => by
    have per : ∀ α, 2 * μ * ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫ - μ ^ 2 * ‖φ α‖ ^ 2
        ≤ ‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2 := fun α => by
      have h0 := sq_nonneg (‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))
        - μ • φ α‖)
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at h0
      have hip : ⟪(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α)), φ α⟫
          = ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫ := by
        rw [real_inner_comm, inner_starProjection_of_mem (hφ α), real_inner_comm]
      rw [hip] at h0
      linarith only [h0]
    calc 2 * μ * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫)
          - μ ^ 2 * (∑ α, ‖φ α‖ ^ 2)
        = ∑ α, (2 * μ * ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫ - μ ^ 2 * ‖φ α‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ α, ‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2 :=
          Finset.sum_le_sum fun α _ => per α
  have hCd : (∑ α, ‖(H 0).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
      ≤ 2 / 9 * spread x * ∑ α, ‖φ α‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => ladder_constant_le_spread hm (hE 0) (hφ α)
  have hsplit : ∀ c : Fin 7 → ℝ,
      (∑ i, c i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2)
        = 2 / 9 * (∑ α, ‖φ α‖ ^ 2) * ∑ i, c i * ω i := fun c => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination c i / 9 * hw i
  rw [hsplit] at hC hT
  exact projection_scalar hn0 (spread_nonneg x)
    (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hω i))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hx0 i) (hω i)) h1 hT hCd hC hB hM

end Ladder

variable {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}

/-- III.1.4 (Q), including the realization of the slices by (L). For zero mass we set
all the slice weights to zero. -/
theorem self_quadratic_moment (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (j : ℕ) (hj : 2 ≤ j) :
    let D := sixHarmonics u x
    ∃ ω : Fin 7 → ℝ, (∀ i, 0 ≤ ω i) ∧ (degreeMass u j ≠ 0 → ∑ i, ω i = 1) ∧
      (degreeMass u j = 0 → ∀ i, ω i = 0) ∧
      (∀ i, (2 * (j : ℝ) + 5) * ∑ α, ‖(sphericalHarmonic 6 (j - 1)).starProjection
        (sphereMul 6 (e i) (harmonicProj 6 j fun η => u η α))‖ ^ 2 =
          j * degreeMass u j * ω i) ∧
      D.M j = 2 * j / (2 * j + 7 : ℝ) * D.q j * ∑ i, (1 - x i) * ω i ∧
      D.M j ≤ 2 * j / (2 * j + 7 : ℝ) * D.q j := by
  obtain ⟨hx0, -, hx7⟩ := frame_weights hF hs
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  obtain ⟨ω, hω, h1, h0, hw, hM⟩ := ladder_slices
    (fun i => sphere_harmonicLadder (e.norm_eq_one i)) (sum_sphereMul_basis e) hx7 l
    (φ := fun α => harmonicProj 6 (l + 1) fun η => u η α)
    (fun α => harmonicProj_mem 6 (l + 1) _) (degreeMass_eq u (l + 1))
    (M := weightedMass u (l + 1)) (by
      rw [weightedMass]
      simp_rw [← real_inner_self_eq_norm_sq]
      exact integral_lengthDefect_inner hF hs _ _)
  refine ⟨ω, hω, h1, h0, fun i => ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    push_cast
    linear_combination hw i
  have ht' := sub_pos.mpr ht
  have hq : (sixHarmonics u x).q (l + 1) = degreeMass u (l + 1) / (linkEnergy u - 6) :=
    ite_eq_right (by omega)
  have hm : (sixHarmonics u x).M (l + 1) = weightedMass u (l + 1) / (linkEnergy u - 6) :=
    ite_eq_right (by omega)
  rw [hm, hq]
  push_cast
  have he : weightedMass u (l + 1) / (linkEnergy u - 6) =
      2 * ((l : ℝ) + 1) / (2 * ((l : ℝ) + 1) + 7) *
        (degreeMass u (l + 1) / (linkEnergy u - 6)) * ∑ i, (1 - x i) * ω i := by
    field_simp
    linear_combination hM
  refine ⟨he, ?_⟩
  rw [he]
  have hn : 0 ≤ degreeMass u (l + 1) := by
    rw [degreeMass_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply mul_le_of_le_one_right (by positivity)
  refine (Finset.sum_le_sum (fun i _ => show (1 - x i) * ω i ≤ ω i from
    mul_le_of_le_one_left (hω i) (by linarith only [hx0 i]))).trans ?_
  by_cases h : degreeMass u (l + 1) = 0
  · simp only [h0 h, Finset.sum_const_zero, zero_le_one]
  · exact (h1 h).le

private theorem slice_chord {ω : Fin 7 → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hxX : ∀ i, x i ≤ x 0) (hω : ∀ i, 0 ≤ ω i) (h1 : ∑ i, ω i ≤ 1) :
    ∑ i, (1 - x i) ^ 2 * ω i ≤ 1 + (x 0 - 2) * ∑ i, x i * ω i := by
  refine le_trans ?_ (add_le_add_left h1 _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_nonneg (hω i) (mul_nonneg (hx0 i) (sub_nonneg.mpr (hxX i)))]

private theorem quadratic_normalization {D : SixHarmonics} {n M t : ℝ} {ω : Fin 7 → ℝ}
    (ht : 0 < t) (hq : D.q 2 = n / t) (hm : D.M 2 = M / t)
    (h1 : n ≠ 0 → ∑ i, ω i = 1) (h0 : n = 0 → ∀ i, ω i = 0)
    (hM : D.M 2 = 4 / 11 * D.q 2 * ∑ i, (1 - x i) * ω i) :
    (D.q 2 ≠ 0 → ∑ i, ω i = 1) ∧ D.θ = ∑ i, x i * ω i ∧
      D.M 2 = 4 * (1 - D.θ) * D.q 2 / 11 ∧
      11 * M = 4 * (1 - ∑ i, x i * ω i) * n := by
  have hn : n ≠ 0 ↔ D.q 2 ≠ 0 := by rw [hq, ne_eq, ne_eq, div_eq_zero_iff]; simp [ht.ne']
  have hsum : (∑ i, (1 - x i) * ω i) = (∑ i, ω i) - ∑ i, x i * ω i := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [hsum] at hM
  have he : D.M 2 = 4 * (1 - ∑ i, x i * ω i) * D.q 2 / 11 := by
    by_cases h : n = 0
    · rw [hM, hq, h, zero_div]; ring
    · rw [hM, h1 h]; ring
  have hθ : D.θ = ∑ i, x i * ω i := by
    by_cases h : n = 0
    · simp only [SixHarmonics.θ, hq, h, zero_div, ↓reduceIte, h0 h, mul_zero,
        Finset.sum_const_zero]
    · rw [SixHarmonics.θ, ite_eq_right (hn.mp h), he]
      have hq' := hn.mp h
      field_simp
      ring
  refine ⟨fun h => h1 (hn.mpr h), hθ, hθ.symm ▸ he, ?_⟩
  rw [hm, hq] at he
  field_simp at he
  linarith only [he]

private theorem quadratic_cap {ω : Fin 7 → ℝ}
    (h0 : degreeMass u 2 = 0 → ∀ i, ω i = 0)
    (hw : ∀ i, 9 * ∑ α, ‖(sphericalHarmonic 6 1).starProjection
      (sphereMul 6 (e i) (harmonicProj 6 2 fun η => u η α))‖ ^ 2 =
        2 * degreeMass u 2 * ω i) (i : Fin 7) : ω i ≤ 6 / 7 := by
  let m := fun i => sphereMul 6 (e i)
  let φ := fun α => harmonicProj 6 2 fun η => u η α
  have hl : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (m i) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have hφ : ∀ α, φ α ∈ sphericalHarmonic 6 2 := fun _ => harmonicProj_mem 6 2 _
  by_cases hn : degreeMass u 2 = 0
  · rw [h0 hn i]; norm_num
  have hn' : 0 < degreeMass u 2 := lt_of_le_of_ne
    (by rw [degreeMass_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hn)
  obtain ⟨o, ho, ho1⟩ := exists_one_normSq_proj_one (d := 6) e
  have ho1' : ∀ χ, ‖(sphericalHarmonic 6 1).starProjection χ‖ ^ 2 =
      7 * ∑ k, ⟪χ, m k o⟫ ^ 2 := fun χ => by rw [ho1 χ]; unfold m; norm_num
  apply le_of_mul_le_mul_left _ (show 0 < 2 * degreeMass u 2 by exact mul_pos (by norm_num) hn')
  rw [← hw i, degreeMass_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun α _ =>
    ladder_slice_cap hl (sum_sphereMul_basis e) (fun i k ψ => sphereMul_comm (e i) (e k) ψ)
      ho ho1' (hφ α) i

private theorem quadratic_pair (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) {B : ℝ}
    (hp : (∑ α, ‖(sphericalHarmonic 6 4).starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 2 fun η => u η α))‖ ^ 2) ≤ degreeMass u 2 * B) :
    (sixHarmonics u x).N 2 ^ 2 ≤ (sixHarmonics u x).q 2 * (sixHarmonics u x).q 4 * B := by
  have hq : ∀ j, j ≠ 1 → (sixHarmonics u x).q j = degreeMass u j / (linkEnergy u - 6) :=
    fun _ hj => ite_eq_right hj
  have hN : (sixHarmonics u x).N 2 = weightedPair u 2 / (linkEnergy u - 6) :=
    rfl
  have ht' := sub_pos.mpr ht
  let m := fun i => sphereMul 6 (e i)
  let φ := fun α => harmonicProj 6 2 fun η => u η α
  have hcs := sq_sum_inner_quadraticOp_le m (fun i => 1 - x i) φ
    (H := sphericalHarmonic 6) (j := 4)
    (ψ := fun α => harmonicProj 6 4 fun η => u η α) (fun _ => harmonicProj_mem 6 4 _)
  have hn4 : 0 ≤ degreeMass u 4 := by
    rw [degreeMass_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : weightedPair u 2 = ∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ α),
      harmonicProj 6 4 fun η => u η α⟫ := integral_lengthDefect_inner hF hs 2 4
  rw [← hpair, ← degreeMass_eq u 4] at hcs
  rw [hN, hq 2 (by norm_num), hq 4 (by norm_num), div_pow, div_mul_div_comm,
    div_mul_eq_mul_div, sq (linkEnergy u - 6)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg ht'.le ht'.le)
  exact (hcs.trans (mul_le_mul_of_nonneg_right hp hn4)).trans_eq (mul_right_comm _ _ _)

private theorem quadratic_four (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {ω : Fin 7 → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hw : ∀ i, 9 * ∑ α, ‖(sphericalHarmonic 6 1).starProjection
      (sphereMul 6 (e i) (harmonicProj 6 2 fun η => u η α))‖ ^ 2 =
        2 * degreeMass u 2 * ω i)
    (hM : 11 * weightedMass u 2 = 4 * (1 - ∑ i, x i * ω i) * degreeMass u 2) :
    (∑ α, ‖(sphericalHarmonic 6 4).starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 2 fun η => u η α))‖ ^ 2) ≤ degreeMass u 2 *
        (0.098 * spread x + 0.106 * min (spread x) (∑ i, x i * ω i) +
        0.056 * (∑ i, (1 - x i) ^ 2 * ω i) - 0.020 * (1 - ∑ i, x i * ω i) ^ 2) := by
  obtain ⟨hx0, -, hx7⟩ := frame_weights hF hs
  have hmass : weightedMass u 2 = ∑ α,
      ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 2 fun η => u η α), harmonicProj 6 2 fun η => u η α⟫ := by
    rw [weightedMass]
    simp_rw [← real_inner_self_eq_norm_sq]
    exact integral_lengthDefect_inner hF hs 2 2
  rw [hmass] at hM
  simp only [degreeMass_eq u 2] at hw hM ⊢
  exact ladder_projection_four (fun i => sphere_harmonicLadder (e.norm_eq_one i))
    (sum_sphereMul_basis e) hx0 hx7
    (fun _ _ h => hasSum_quadraticOp e (fun i => 1 - x i) h)
    (φ := fun α => harmonicProj 6 2 fun η => u η α)
    (fun _ => harmonicProj_mem 6 2 _) hω hw hM

private theorem normalized_quadratic_slices (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    ∃ ω : Fin 7 → ℝ, (∀ i, 0 ≤ ω i) ∧ (∀ i, ω i ≤ 6 / 7) ∧
      (degreeMass u 2 ≠ 0 → ∑ i, ω i = 1) ∧
      (degreeMass u 2 = 0 → ∀ i, ω i = 0) ∧
      (∀ i, 9 * ∑ α, ‖(sphericalHarmonic 6 1).starProjection
        (sphereMul 6 (e i) (harmonicProj 6 2 fun η => u η α))‖ ^ 2 =
          2 * degreeMass u 2 * ω i) ∧
      (D.q 2 ≠ 0 → ∑ i, ω i = 1) ∧ D.θ = ∑ i, x i * ω i ∧
      D.M 2 = 4 * (1 - D.θ) * D.q 2 / 11 ∧
      11 * weightedMass u 2 = 4 * (1 - ∑ i, x i * ω i) * degreeMass u 2 := by
  obtain ⟨ω, hω, h1, h0, hw, hM, -⟩ := self_quadratic_moment hF hs ht 2 (by norm_num)
  norm_num only [Nat.cast_ofNat, Nat.reduceSub] at hw hM
  have hq : ∀ j, j ≠ 1 → (sixHarmonics u x).q j = degreeMass u j / (linkEnergy u - 6) :=
    fun _ hj => ite_eq_right hj
  have hm : (sixHarmonics u x).M 2 = weightedMass u 2 / (linkEnergy u - 6) :=
    rfl
  have ht' := sub_pos.mpr ht
  obtain ⟨hq1, hθ, hMθ, hM'⟩ := quadratic_normalization (x := x) ht' (hq 2 (by norm_num))
    hm h1 h0 hM
  have hcap := quadratic_cap (u := u) (e := e) h0 hw
  exact ⟨ω, hω, hcap, h1, h0, hw, hq1, hθ, hMθ, hM'⟩

/-- III.1.4 (Q) at degree two, (Q1) and both estimates of (Q4), with the consequent bound on
the normalized pairing. The projection inequality is multiplied through by the mass so
that it holds even for a vanishing quadratic part. -/
theorem self_quadratic_projection (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    ∃ ω : Fin 7 → ℝ, (∀ i, 0 ≤ ω i) ∧ (∀ i, ω i ≤ 6 / 7) ∧
      (D.q 2 ≠ 0 → ∑ i, ω i = 1) ∧ D.θ = ∑ i, x i * ω i ∧
      D.M 2 = 4 * (1 - D.θ) * D.q 2 / 11 ∧
      (degreeMass u 2 = 0 → ∀ i, ω i = 0) ∧
      (∀ i, 9 * ∑ α, ‖(sphericalHarmonic 6 1).starProjection
        (sphereMul 6 (e i) (harmonicProj 6 2 fun η => u η α))‖ ^ 2 =
          2 * degreeMass u 2 * ω i) ∧
      (D.q 2 ≠ 0 → 0 < spread x →
        let r := max (1 - D.θ) 0
        (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x) ≤
          x 0 - (x 0 - 1 + r) * r ^ 2 / (6 * spread x)) ∧
      let U₂ := ∑ i, (1 - x i) ^ 2 * ω i
      let B := 0.098 * spread x + 0.106 * min (spread x) D.θ +
        0.056 * U₂ - 0.020 * (1 - D.θ) ^ 2
      U₂ ≤ 1 + (x 0 - 2) * D.θ ∧
      (∑ α, ‖(sphericalHarmonic 6 4).starProjection
        (quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 2 fun η => u η α))‖ ^ 2) ≤ degreeMass u 2 * B ∧
      D.N 2 ^ 2 ≤ D.q 2 * D.q 4 * B := by
  obtain ⟨hx0, hxX, -⟩ := frame_weights hF hs
  obtain ⟨ω, hω, hcap, h1, h0, hw, hq1, hθ, hMθ, hM'⟩ := normalized_quadratic_slices hF hs ht
  refine ⟨ω, hω, hcap, hq1, hθ, hMθ, h0, hw, ?_, ?_⟩
  · intro hn hd
    rw [hθ]
    exact self_frame_moment_le hxX hω hcap (hq1 hn) hd
  have hw1 : ∑ i, ω i ≤ 1 := by
    by_cases hn : degreeMass u 2 = 0
    · simp only [h0 hn, Finset.sum_const_zero, zero_le_one]
    · exact (h1 hn).le
  have hp := quadratic_four hF hs hω hw hM'
  rw [← hθ] at hp
  exact ⟨by rw [hθ]; exact slice_chord hx0 hxX hω hw1, hp, quadratic_pair hF hs ht hp⟩

end HarmonicMap
