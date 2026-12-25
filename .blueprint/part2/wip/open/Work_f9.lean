module

public import P2.Work_f7
public import P2.Work_f8b
public import P2.Work_f6
public import P2.Work_f4main
public import P2.SevenScalar
public import HarmonicMap.LinearAlgebra.OrthonormalTrace

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The omitted column of the seven-column test has at least the energy of its scalar part. -/
theorem seventh_column_ge (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {N : (𝔼 6) →L[ℝ] 𝔼 k} {w₀ : 𝔼 k} {a : 𝔼 6}
    {χ₀ σ Z : ℝ} {b : 𝔼 k} (hb : ‖b‖ = 1) (hNb : ∀ v, ⟪N v, b⟫ = 0)
    (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0) {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0)
    (hc0 : ∀ i, 0.086 ≤ c i ∧ c i ≤ 0.6326) (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669)
    (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hσ2 : 0.976944 ≤ σ ^ 2) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ)
    (hres : ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 0.02306)
    (ha : ‖a‖ ^ 2 ≤ 0.006624) (hw : ‖w₀‖ ^ 2 ≤ 0.00865) (haw : 46 / 9 * ‖a‖ ^ 2 ≤ 6.25 * ‖w₀‖ ^ 2)
    (hwb : ⟪w₀, b⟫ = 1.55 / σ * ⟪sphereAverage u, b⟫) (hwu : ⟪sphereAverage u, w₀⟫ ≤ 0.0056 * σ)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 0.16) (hχ : 1 + 0.23 * Z ≤ χ₀)
    (hmean : ∀ T h G H, QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) ⟪sphereAverage u, b⟫ T h →
      0 ≤ G → 0 ≤ H → G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) →
      H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) →
      36 * ⟪sphereAverage u, b⟫ ^ 2 ≤ Z * (3.276 * G + 9.896 * H) ^ 2) :
    scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
      ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b
          - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ) := by
  have hUc := hu.contDiffOn
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hUc.continuousOn
  -- `y = ⟨u, b⟩`, its mean `β = ⟨ū, b⟩`, and the splitting
  have hysm : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hUc.inner ℝ contDiffOn_const
  have h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪u ξ, b⟫ ∂(sphereMeasure (𝔼 6)) = 0 := fun v => by
    rw [sphere_integral_inner_mul_inner (d := 6) hUc v b, hb1 v, zero_div]
  have hyβ : ∫ ξ, (⟪u ξ, b⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = ⟪sphereAverage u, b⟫ := by
    have h := integral_inner (𝕜 := ℝ) (integrable_sphere_of_continuous 6 _ cu) b
    calc ∫ ξ, (⟪u ξ, b⟫ : ℝ) ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, (⟪b, u ξ⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm _ _)
      _ = ⟪b, ∫ ξ, u ξ ∂(sphereMeasure (𝔼 6))⟫ := h
      _ = ⟪sphereAverage u, b⟫ := by rw [real_inner_comm]; rfl
  obtain ⟨T, h, hs⟩ := exists_quadraticSplit hysm h1 hyβ
  -- the two norms
  obtain ⟨G, hGdef⟩ : ∃ G, G = √(∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = √(∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) := ⟨_, rfl⟩
  have hGnn : 0 ≤ G := hGdef ▸ Real.sqrt_nonneg _
  have hHnn : 0 ≤ H := hHdef ▸ Real.sqrt_nonneg _
  have hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [hGdef, Real.sq_sqrt (integral_nonneg fun ξ => sq_nonneg _)]
  have hH2 : H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [hHdef, Real.sq_sqrt (integral_nonneg fun ξ => sq_nonneg _)]
  -- `S = ∑ cᵢ` and the pointwise bound on `N`
  have hNframe : ∀ v : 𝔼 6, ‖N v‖ ^ 2 = ∑ i, c i * ⟪v, e i⟫ ^ 2 := fun v => by
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right, hN, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [real_inner_comm (e i) v]; ring
  have hNle : ∀ v : 𝔼 6, ‖N v‖ ^ 2 ≤ 0.6326 * ‖v‖ ^ 2 := fun v => by
    rw [hNframe v, ← e.sum_sq_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_comm (e i) v]
    exact mul_le_mul_of_nonneg_right (hc0 i).2 (sq_nonneg _)
  have hScard : ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2 = ∑ i, c i := by
    have hsum := sum_normSq_apply_orthonormalBasis (EuclideanSpace.basisFun (Fin 7) ℝ) e N
    simp only [EuclideanSpace.basisFun_apply] at hsum
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, hN i i]; simp
  have hNa : ∀ v : 𝔼 6, ‖v‖ ^ 2 ≤ ‖a‖ ^ 2 → 4 * ‖N v‖ ^ 2 ≤ 0.13 ^ 2 := fun v hv => by
    have := hNle v
    nlinarith [this, ha, hv, sq_nonneg (‖v‖)]
  set β : ℝ := ⟪sphereAverage u, b⟫ with hβdef
  have hσ9884 : 0.9884 ≤ σ := by nlinarith [hσ2, hσ0, sq_nonneg (σ - 0.9884)]
  -- adjoint vector `g₀`
  set g₀ : 𝔼 6 := (N).adjoint w₀ with hg0def
  have hadj : ∀ ξ : 𝔼 6, (⟪N ξ, w₀⟫ : ℝ) = ⟪ξ, g₀⟫ := fun ξ => by
    rw [hg0def]; exact (ContinuousLinearMap.adjoint_inner_right N ξ w₀).symm
  have hg0norm : ‖g₀‖ ^ 2 ≤ 0.6326 * ‖w₀‖ ^ 2 := by
    have h1g : ‖g₀‖ ^ 2 = ⟪N g₀, w₀⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 2 [hg0def]
      exact ContinuousLinearMap.adjoint_inner_right N g₀ w₀
    have h2g : (‖g₀‖ ^ 2) ^ 2 ≤ ‖g₀‖ ^ 2 * (0.6326 * ‖w₀‖ ^ 2) := by
      have h3 := pow_le_pow_left₀ (sq_nonneg _) (h1g.le.trans (real_inner_le_norm _ _)) 2
      have h4 := mul_le_mul_of_nonneg_right (hNle g₀) (sq_nonneg ‖w₀‖)
      rw [mul_pow] at h3; nlinarith [h3, h4]
    rcases eq_or_lt_of_le (sq_nonneg ‖g₀‖) with h0 | h0
    · rw [← h0]; positivity
    · rw [pow_two (‖g₀‖ ^ 2)] at h2g; exact le_of_mul_le_mul_left h2g h0
  -- F7 applied with `z = β + ⟨ξ, T ξ⟩`
  have hF7 := seventh_excess_ge hu hharm N w₀ a χ₀ hb hNb
    (S := ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) rfl hNa
    (z := fun ζ => β + ⟪ζ, T ζ⟫) (continuous_const.add (continuous_sphere_quadratic T))
  -- the component bounds
  have hF8b := product_part_ge hs hysm h1 a g₀ χ₀
  have hF4 := pairing_low_ge hu hs hN (fun i => (hc0 i).1) hc1 hcL hcS hσ9884 hp hGnn hG2
  have hF5 := pairing_high_sq_le hu hs hN hcS hσ2 hp hGnn hG2
  obtain ⟨E₁, hcoleq, hE1⟩ := mean_term_eq hu hb1 hs hN hcS hσ2 hp w₀ a χ₀ hw hres
  -- `|I2'| ≤ 0.0973 (|β| + 5.197 G) H`
  have hI2abs : |∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))|
      ≤ 0.0973 * ((|β| + 5.197 * G) * H) := by
    rw [abs_le]
    refine abs_le_of_sq_le_sq' ?_ (by positivity)
    rw [← hH2] at hF5
    calc (∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))) ^ 2
        ≤ 0.0973 ^ 2 * ((|β| + 5.197 * G) ^ 2 * H ^ 2) := hF5
      _ = (0.0973 * ((|β| + 5.197 * G) * H)) ^ 2 := by ring
  have hχpos : (0 : ℝ) < χ₀ := by linarith [hχ, hZ0]
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) :=
    cu.inner (N.continuous.comp continuous_subtype_val)
  have cq := continuous_sphere_quadratic T
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), b⟫ : ℝ) :=
    cu.inner continuous_const
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  -- `I4 = I1 + I2'`
  have hI4split : (∫ ξ, ⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)) := by
    have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) :=
      continuous_const.add cq
    have ip1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪u (ξ : 𝔼 6), N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cp.mul (cz.pow 2))
    have ip2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪u (ξ : 𝔼 6), N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cp.mul (ch.mul cz))
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
        = ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
          + ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) := fun ξ => by rw [hs.eq (ξ : 𝔼 6)]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add ip1 ip2]
  -- `Ycol = β² + G² + H²`
  have hYcoleq : (∫ ξ, (⟪u ξ, b⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6))) = β ^ 2 + G ^ 2 + H ^ 2 := by
    rw [hs.integral_sq, ← hG2, ← hH2]
  -- `I2int = second`
  have hI2eq : (∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪(ξ : 𝔼 6), g₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hadj])
  rw [← hI2eq] at hF8b
  -- `hβ36` from `hmean`
  have hβ36 := hmean T h G H hs hGnn hHnn hG2 hH2
  -- the `J` bounds
  have hJ : |∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))|
      ≤ 0.0375 * (G * H) := by
    rw [abs_le]
    refine abs_le_of_sq_le_sq' ?_ (by positivity)
    have hB9 := hs.sq_integral_linear_mul_le a
    rw [← hG2, ← hH2] at hB9
    nlinarith [hB9, ha, mul_nonneg (sq_nonneg G) (sq_nonneg H)]
  have hJp : |∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))|
      ≤ 0.0341 * (G * H) := by
    rw [abs_le]
    refine abs_le_of_sq_le_sq' ?_ (by positivity)
    have hB9 := hs.sq_integral_linear_mul_le g₀
    rw [← hG2, ← hH2] at hB9
    nlinarith [hB9, hg0norm, hw, mul_nonneg (sq_nonneg G) (sq_nonneg H)]
  have hJ5 : |∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))| ≤ 0.0815 * H ^ 2 := by
    have hf8 := (hs.linear_integrals a).2.2.2
    rw [← hH2] at hf8
    have hanorm : ‖a‖ ≤ 0.0815 := by nlinarith [ha, norm_nonneg a]
    exact hf8.trans (mul_le_mul_of_nonneg_right hanorm (sq_nonneg H))
  have hJ5p : |∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))| ≤ 0.074 * H ^ 2 := by
    have hf8 := (hs.linear_integrals g₀).2.2.2
    rw [← hH2] at hf8
    have hgnorm : ‖g₀‖ ≤ 0.074 := by nlinarith [hg0norm, hw, norm_nonneg g₀]
    exact hf8.trans (mul_le_mul_of_nonneg_right hgnorm (sq_nonneg H))
  have hE1' : E₁ ^ 2 ≤ 0.0124 * (G ^ 2 + H ^ 2) := by rw [hG2, hH2]; exact hE1
  have hSle : (∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) ≤ 2.5279 := by rw [hScard]; exact hcS
  have hcombine := seven_column_final hGnn hHnn hσ0 hσ1 hσ2 hZ0 hZ1 hχ hχpos
    hSle (sq_nonneg ‖a‖) haw hwu hwb hF8b hI4split hcoleq hYcoleq hβ36
    hJ hJ5 hJp hJ5p hF4 hI2abs hE1'
  exact sub_nonneg.mp (le_trans hcombine hF7)

end HarmonicMap
