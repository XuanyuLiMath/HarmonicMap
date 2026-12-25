module

public import P2.Work_f1

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- `∑ ‖T eᵢ‖² = (63/2) G²`. -/
theorem sum_normSq_T_frame {y : (𝔼 6) → ℝ} (hs : QuadraticSplit y β T h)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {G : ℝ}
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    ∑ i, ‖T (e i)‖ ^ 2 = 63 / 2 * G ^ 2 := by
  have hq := hs.integral_quadratic_sq e; rw [← hG2] at hq; linarith

/-- **(F4)** The pairing with the omitted field dominates the retained square. -/
theorem pairing_low_ge (hu : IsSmoothLink 6 k u) {y : (𝔼 6) → ℝ}
    (hs : QuadraticSplit y β T h)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) (hc0 : ∀ i, 0.086 ≤ c i)
    (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669) (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279)
    {σ : ℝ} (hσ : 0.9884 ≤ σ) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ) {G : ℝ}
    (hG : 0 ≤ G) (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G) - 0.00792 * (|β| + 5.197 * G) ^ 2
      ≤ ∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) := N.continuous.comp continuous_subtype_val
  have cq := continuous_sphere_quadratic T
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) := cu.inner cN
  have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 :=
    (continuous_const.add cq).pow 2
  have hunorm : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u (ξ : 𝔼 6)‖ = 1 := fun ξ =>
    mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  -- `z² ≤ (|β| + 5.197 G)²`
  have hzbound : ∀ ξ : sphere (0 : 𝔼 6) 1, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ≤ (|β| + 5.197 * G) ^ 2 := by
    intro ξ
    have hq := hs.sq_quadratic_le (mem_sphere_zero_iff_norm.mp ξ.2)
    rw [← hG2] at hq
    have hqa : |⟪(ξ : 𝔼 6), T ξ⟫| ≤ 5.197 * G := by
      rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith [hq, sq_nonneg G]) (by positivity)
    have hz : |β + ⟪(ξ : 𝔼 6), T ξ⟫| ≤ |β| + 5.197 * G := (abs_add _ _).trans (by linarith [hqa])
    calc (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 = |β + ⟪(ξ : 𝔼 6), T ξ⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (|β| + 5.197 * G) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
  have iq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cq
  have iq2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.pow 2)
  have iz1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫)
      (sphereMeasure (𝔼 6)) := iq.const_mul (2 * β)
  -- `∫ z² = β² + G²`
  have hzsq : (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))) = β ^ 2 + G ^ 2 := by
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
        = β ^ 2 + (2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2) := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (integrable_const (β ^ 2)) (iz1.add iq2),
      integral_add iz1 iq2,
      integral_const, probReal_univ, integral_const_mul, hs.mean, ← hG2]
    simp
  -- `∫ ‖.6 u - N ξ‖² = .36 - 1.2(.6σ) + (∑c)/7`
  have hNc : ∀ i, ‖N (e i)‖ ^ 2 = c i := fun i => by
    rw [← real_inner_self_eq_norm_sq, hN i i]; simp
  have hNsum : (∫ ξ, ‖N ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = (∑ i, c i) / 7 := by
    rw [integral_normSq_clm (d := 6) N e]; congr 1
    · exact Finset.sum_congr rfl fun i _ => hNc i
    · push_cast; ring
  -- `∫ ‖.6 u - N ξ‖² z² ≤ (|β|+5.197G)² M`, `M ≤ .009481`
  have cM : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 :=
    ((continuous_const.smul cu).sub cN).norm.pow 2
  have hMpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2
      = 0.36 - 1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫ + ‖N ξ‖ ^ 2 := fun ξ => by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, hunorm ξ]
    norm_num; ring
  have hMval : (∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 0.36 - 1.2 * (0.6 * σ) + (∑ i, c i) / 7 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hMpt),
      integral_add (integrable_sphere_of_continuous 6 _ (continuous_const.sub (cp.const_mul _)))
        (integrable_sphere_of_continuous 6 _ (cN.norm.pow 2)),
      integral_add (integrable_const _) ((integrable_sphere_of_continuous 6 _ cp).const_mul _),
      integral_const, probReal_univ, integral_const_mul, hp, hNsum]
    ring
  have hMintle : (∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
      ∂(sphereMeasure (𝔼 6))) ≤ (|β| + 5.197 * G) ^ 2 * 0.009481 := by
    refine le_trans (integral_mono (integrable_sphere_of_continuous 6 _ (cM.mul cz))
      (integrable_sphere_of_continuous 6 _ (cM.mul continuous_const)) fun ξ => ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hzbound ξ) (sq_nonneg _)
    · rw [integral_mul_const, hMval]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : (∑ i, c i) / 7 ≤ 2.5279 / 7 := by linarith
      nlinarith [this, hσ]
  -- the retained square identity
  have hpair : 1.2 * (∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 0.36 * (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, ‖N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        - ∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
            ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        1.2 * (⟪u (ξ : 𝔼 6), N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
        = 0.36 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 + (‖N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
          - ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) := fun ξ => by
      rw [hMpt ξ]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (integrable_sphere_of_continuous 6 _ (cz.const_mul _))
        (integrable_sphere_of_continuous 6 _ ((cN.norm.pow 2).mul cz |>.sub (cM.mul cz))),
      integral_sub (integrable_sphere_of_continuous 6 _ ((cN.norm.pow 2).mul cz))
        (integrable_sphere_of_continuous 6 _ (cM.mul cz)), integral_const_mul]
  -- the two frame sums
  have hTEsum := sum_normSq_T_frame hs e hG2
  have hS1 : (∑ i, c i * ⟪T (e i), e i⟫) ^ 2 ≤ 0.10669 * (63 / 2 * G ^ 2) := by
    have hsum0 := hs.sum_inner_apply e
    have heq : ∑ i, c i * ⟪T (e i), e i⟫ = ∑ i, (c i - 0.36) * ⟪T (e i), e i⟫ := by
      rw [Finset.sum_congr rfl (fun i _ => (by ring : (c i - 0.36) * ⟪T (e i), e i⟫
        = c i * ⟪T (e i), e i⟫ - 0.36 * ⟪T (e i), e i⟫)), Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum0, mul_zero, sub_zero]
    rw [heq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => c i - 0.36)
      (fun i => (⟪T (e i), e i⟫ : ℝ))
    have hTEsqle : ∑ i, (⟪T (e i), e i⟫ : ℝ) ^ 2 ≤ ∑ i, ‖T (e i)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        have hle := abs_real_inner_le_norm (T (e i)) (e i)
        rw [e.norm_eq_one i, mul_one] at hle
        nlinarith [hle, abs_nonneg (⟪T (e i), e i⟫ : ℝ)]
    calc (∑ i, (c i - 0.36) * ⟪T (e i), e i⟫) ^ 2
        ≤ (∑ i, (c i - 0.36) ^ 2) * ∑ i, (⟪T (e i), e i⟫ : ℝ) ^ 2 := hcs
      _ ≤ 0.10669 * (63 / 2 * G ^ 2) := by
        rw [← hTEsum]
        exact mul_le_mul hc1 hTEsqle (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hS2 : 0.086 * (63 / 2 * G ^ 2) ≤ ∑ i, c i * ‖T (e i)‖ ^ 2 := by
    rw [← hTEsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc0 i) (sq_nonneg _)
  -- bound the cross term `∑ cᵢ ⟨T eᵢ, eᵢ⟩`
  have hS1abs : |∑ i, c i * ⟪T (e i), e i⟫| ≤ 1.8334 * G := by
    rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith [hS1, sq_nonneg G]) (by positivity)
  -- final combination
  have hF2 := integral_normSq_mul_low_sq hs hN
  rw [← hG2] at hF2
  have hc7 : 2.52 / 7 * β ^ 2 ≤ (∑ i, c i) / 7 * β ^ 2 := by nlinarith [hcL, sq_nonneg β]
  have hc11 : 2.52 / 11 * G ^ 2 ≤ (∑ i, c i) / 11 * G ^ 2 := by nlinarith [hcL, sq_nonneg G]
  have hcross : -(4 / 63 * 1.8334) * (|β| * G) ≤ 4 / 63 * β * (∑ i, c i * ⟪T (e i), e i⟫) := by
    have h1 : |β| * |∑ i, c i * ⟪T (e i), e i⟫| ≤ |β| * (1.8334 * G) :=
      mul_le_mul_of_nonneg_left hS1abs (abs_nonneg β)
    nlinarith [neg_abs_le (β * (∑ i, c i * ⟪T (e i), e i⟫)),
      abs_mul β (∑ i, c i * ⟪T (e i), e i⟫), h1]
  have hS2b : 8 / 693 * (0.086 * (63 / 2 * G ^ 2)) ≤ 8 / 693 * (∑ i, c i * ‖T (e i)‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hS2 (by norm_num)
  have hgoal : 1.2 * (0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G)
      - 0.00792 * (|β| + 5.197 * G) ^ 2)
      ≤ 1.2 * (∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))) := by
    rw [hpair, hzsq, hF2]
    nlinarith [hc7, hc11, hcross, hS2b, hMintle, sq_nonneg G, mul_nonneg (abs_nonneg β) hG,
      sq_nonneg (|β| + 5.197 * G)]
  linarith [hgoal]

end HarmonicMap
