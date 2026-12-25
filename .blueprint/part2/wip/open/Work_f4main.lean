module

public import P2.Work_f4new

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- The pairing with the omitted field dominates the retained square. -/
theorem pairing_low_ge (hu : IsSmoothLink 6 k u) {y : (𝔼 6) → ℝ}
    (hs : QuadraticSplit y β T h)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) (hc0 : ∀ i, 0.086 ≤ c i)
    (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669) (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279)
    {σ : ℝ} (hσ : 0.9884 ≤ σ) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ) {G : ℝ}
    (hG : 0 ≤ G) (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G) - 0.00792 * (|β| + 5.197 * G) ^ 2
      ≤ ∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cq := continuous_sphere_quadratic T
  have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 :=
    (continuous_const.add cq).pow 2
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cM : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 :=
    ((cu.const_smul (0.6 : ℝ)).sub cN).norm.pow 2
  -- `z² ≤ (|β| + 5.197 G)²`
  have hzbound : ∀ ξ : sphere (0 : 𝔼 6) 1, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ≤ (|β| + 5.197 * G) ^ 2 := by
    intro ξ
    have hq := hs.sq_quadratic_le (mem_sphere_zero_iff_norm.mp ξ.2)
    rw [← hG2] at hq
    have hqa : |⟪(ξ : 𝔼 6), T ξ⟫| ≤ 5.197 * G := by
      rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith [hq, sq_nonneg G]) (by positivity)
    have hz : |β + ⟪(ξ : 𝔼 6), T ξ⟫| ≤ |β| + 5.197 * G := (abs_add_le _ _).trans (by linarith [hqa])
    calc (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 = |β + ⟪(ξ : 𝔼 6), T ξ⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (|β| + 5.197 * G) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hzsq := integral_low_sq_eq hs hG2
  have hMval := integral_proj_normSq_eq hu hN hp
  have cconst : Continuous fun _ : sphere (0 : 𝔼 6) 1 => (|β| + 5.197 * G) ^ 2 := continuous_const
  have hMintle : (∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
      ∂(sphereMeasure (𝔼 6))) ≤ (|β| + 5.197 * G) ^ 2 * 0.009481 := by
    have hb : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
          ≤ (|β| + 5.197 * G) ^ 2 * ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 := fun ξ => by
      rw [mul_comm ((|β| + 5.197 * G) ^ 2)]
      exact mul_le_mul_of_nonneg_left (hzbound ξ) (sq_nonneg _)
    calc (∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
            ∂(sphereMeasure (𝔼 6)))
        ≤ ∫ ξ, (|β| + 5.197 * G) ^ 2 * ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2
            ∂(sphereMeasure (𝔼 6)) :=
          integral_mono (integrable_sphere_of_continuous 6 _ (cM.mul cz))
            (integrable_sphere_of_continuous 6 _ (cconst.mul cM)) hb
      _ = (|β| + 5.197 * G) ^ 2 * ∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2
            ∂(sphereMeasure (𝔼 6)) := integral_const_mul _ _
      _ = (|β| + 5.197 * G) ^ 2 * (0.36 - 1.2 * (0.6 * σ) + (∑ i, c i) / 7) := by rw [hMval]
      _ ≤ (|β| + 5.197 * G) ^ 2 * 0.009481 :=
          mul_le_mul_of_nonneg_left
            (by nlinarith [show (∑ i, c i) / 7 ≤ 2.5279 / 7 from by linarith, hσ]) (sq_nonneg _)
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
        rw [← sq_abs (⟪T (e i), e i⟫ : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    calc (∑ i, (c i - 0.36) * ⟪T (e i), e i⟫) ^ 2
        ≤ (∑ i, (c i - 0.36) ^ 2) * ∑ i, (⟪T (e i), e i⟫ : ℝ) ^ 2 := hcs
      _ ≤ 0.10669 * (63 / 2 * G ^ 2) := by
        rw [← hTEsum]
        exact mul_le_mul hc1 hTEsqle (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hS2 : 0.086 * (63 / 2 * G ^ 2) ≤ ∑ i, c i * ‖T (e i)‖ ^ 2 := by
    rw [← hTEsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc0 i) (sq_nonneg _)
  have hS1abs : |∑ i, c i * ⟪T (e i), e i⟫| ≤ 1.8334 * G := by
    rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith [hS1, sq_nonneg G]) (by positivity)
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
    rw [integral_pairing_low_eq hu T β, hzsq, hF2]
    nlinarith [hc7, hc11, hcross, hS2b, hMintle, sq_nonneg G, mul_nonneg (abs_nonneg β) hG,
      sq_nonneg (|β| + 5.197 * G)]
  linarith [hgoal]

end HarmonicMap
