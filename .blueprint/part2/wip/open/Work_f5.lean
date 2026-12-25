module

public import P2.Work_f4new

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- The pointwise bound `(β + ⟨ξ, T ξ⟩)² ≤ (|β| + 5.197 G)²` on the sphere. -/
theorem low_sq_le (hs : QuadraticSplit y β T h) {G : ℝ} (hG : 0 ≤ G)
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) {ξ : 𝔼 6} (hξ : ‖ξ‖ = 1) :
    (β + ⟪ξ, T ξ⟫) ^ 2 ≤ (|β| + 5.197 * G) ^ 2 := by
  have hq := hs.sq_quadratic_le hξ
  rw [← hG2] at hq
  have hqa : |⟪ξ, T ξ⟫| ≤ 5.197 * G := by
    rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith [hq, sq_nonneg G]) (by positivity)
  have hz : |β + ⟪ξ, T ξ⟫| ≤ |β| + 5.197 * G := (abs_add_le _ _).trans (by linarith [hqa])
  calc (β + ⟪ξ, T ξ⟫) ^ 2 = |β + ⟪ξ, T ξ⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (|β| + 5.197 * G) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz 2

/-- The pairing with the omitted field against the remainder is small in `L²`. -/
theorem pairing_high_sq_le (hu : IsSmoothLink 6 k u) (hs : QuadraticSplit y β T h)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) (hcS : ∑ i, c i ≤ 2.5279)
    {σ : ℝ} (hσ2 : 0.976944 ≤ σ ^ 2)
    (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ) {G : ℝ} (hG : 0 ≤ G)
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    (∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ 0.0973 ^ 2 * ((|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) := cu.inner cN
  have cq := continuous_sphere_quadratic T
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) :=
    continuous_const.add cq
  have cw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) * (β + ⟪(ξ : 𝔼 6), T ξ⟫) :=
    ch.mul cz
  have ipsub : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) - 0.6 * σ :=
    cp.sub continuous_const
  -- `∫ h (β + q) = 0`
  have ibh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β * h (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := (integrable_sphere_of_continuous 6 _ ch).const_mul β
  have iqh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.mul ch)
  have hz0 : (∫ ξ, h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6))) = 0 := by
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) = β * h ξ + ⟪(ξ : 𝔼 6), T ξ⟫ * h ξ := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add ibh iqh,
      integral_const_mul, hs.rest_zero, hs.integral_quadratic_mul_rest, mul_zero, add_zero]
  -- replace `⟪u, N ξ⟫` by `⟪u, N ξ⟫ - 0.6 σ`
  have iw : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cw
  have hrepl : (∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, (⟪u ξ, N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
          ∂(sphereMeasure (𝔼 6)) := by
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
        = (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
          + 0.6 * σ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) := fun ξ => by ring
    have if1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (ipsub.mul cw)
    have if2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        0.6 * σ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)))
        (sphereMeasure (𝔼 6)) := iw.const_mul (0.6 * σ)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add if1 if2, integral_const_mul, hz0, mul_zero, add_zero]
  rw [hrepl]
  -- Cauchy–Schwarz
  have hCS := sq_integral_le_of_sq_le
    (h := fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)))
    (f := fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) ^ 2)
    (g := fun ξ : sphere (0 : 𝔼 6) 1 => (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2)
    (integrable_sphere_of_continuous 6 _ (ipsub.mul cw))
    (integrable_sphere_of_continuous 6 _ (ipsub.pow 2))
    (integrable_sphere_of_continuous 6 _ (cw.pow 2))
    (fun ξ => sq_nonneg _) (fun ξ => sq_nonneg _) (fun ξ => le_of_eq (by rw [mul_pow]))
  have hF3 := integral_sq_pairing_sub_le hu hN hcS hσ2 hp
  -- bound `∫ (h z)² ≤ (|β|+5.197 G)² ∫ h²`
  have cconst : Continuous fun _ : sphere (0 : 𝔼 6) 1 => (|β| + 5.197 * G) ^ 2 := continuous_const
  have ch2 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) ^ 2 := ch.pow 2
  have hHZ : (∫ ξ, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ (|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have hb : ∀ ξ : sphere (0 : 𝔼 6) 1, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2
        ≤ (|β| + 5.197 * G) ^ 2 * h ξ ^ 2 := fun ξ => by
      rw [mul_pow, mul_comm ((|β| + 5.197 * G) ^ 2)]
      exact mul_le_mul_of_nonneg_left (low_sq_le hs hG hG2 (mem_sphere_zero_iff_norm.mp ξ.2))
        (sq_nonneg _)
    calc (∫ ξ, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2 ∂(sphereMeasure (𝔼 6)))
        ≤ ∫ ξ, (|β| + 5.197 * G) ^ 2 * h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
          integral_mono (integrable_sphere_of_continuous 6 _ (cw.pow 2))
            (integrable_sphere_of_continuous 6 _ (cconst.mul ch2)) hb
      _ = (|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := integral_const_mul _ _
  -- combine
  have hfnn : 0 ≤ ∫ ξ, (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  have hgnn : 0 ≤ ∫ ξ, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  have hX : 0 ≤ (|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun ξ => sq_nonneg _)
  calc (∫ ξ, (⟪u ξ, N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ (∫ ξ, (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) ^ 2 ∂(sphereMeasure (𝔼 6)))
          * ∫ ξ, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2 ∂(sphereMeasure (𝔼 6)) := hCS
    _ ≤ 0.00943 * ((|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) :=
        mul_le_mul hF3 hHZ hgnn (by norm_num)
    _ ≤ 0.0973 ^ 2 * ((|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) :=
        mul_le_mul_of_nonneg_right (by norm_num) hX

end HarmonicMap
