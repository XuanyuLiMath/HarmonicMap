module

public import P2.Work_f1

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- `∑ ‖T eᵢ‖² = (63/2) G²`. -/
theorem sum_normSq_T_frame (hs : QuadraticSplit y β T h)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {G : ℝ}
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    ∑ i, ‖T (e i)‖ ^ 2 = 63 / 2 * G ^ 2 := by
  have hq := hs.integral_quadratic_sq e; rw [← hG2] at hq; linarith

/-- `∫ (β + ⟨ξ, T ξ⟩)² = β² + G²`. -/
theorem integral_low_sq_eq (hs : QuadraticSplit y β T h) {G : ℝ}
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))) = β ^ 2 + G ^ 2 := by
  have cq := continuous_sphere_quadratic T
  have iq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cq
  have iq2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.pow 2)
  have iz1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫)
      (sphereMeasure (𝔼 6)) := iq.const_mul (2 * β)
  have iz : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2)
      (sphereMeasure (𝔼 6)) := iz1.add iq2
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
      = β ^ 2 + (2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2) := fun ξ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (integrable_const (β ^ 2)) iz, integral_add iz1 iq2,
    integral_const, probReal_univ, integral_const_mul, hs.mean, ← hG2]
  simp

/-- `∫ ‖.6 u - N ξ‖² = .36 - 1.2 (.6 σ) + (∑ c)/7`. -/
theorem integral_proj_normSq_eq (hu : IsSmoothLink 6 k u)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) {σ : ℝ}
    (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ) :
    (∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 0.36 - 1.2 * (0.6 * σ) + (∑ i, c i) / 7 := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) := cu.inner cN
  have hunorm : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u (ξ : 𝔼 6)‖ = 1 := fun ξ =>
    mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  have hNc : ∀ i, ‖N (e i)‖ ^ 2 = c i := fun i => by
    rw [← real_inner_self_eq_norm_sq, hN i i]; simp
  have hNsum : (∫ ξ, ‖N ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = (∑ i, c i) / 7 := by
    rw [integral_normSq_clm (d := 6) N e]; congr 1
    · exact Finset.sum_congr rfl fun i _ => hNc i
    · push_cast; ring
  have ip : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cp
  have iN : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖N (ξ : 𝔼 6)‖ ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cN.norm.pow 2)
  have ipm : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => -1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫)
      (sphereMeasure (𝔼 6)) := ip.const_mul (-1.2)
  have isum : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => -1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫ + ‖N ξ‖ ^ 2)
      (sphereMeasure (𝔼 6)) := ipm.add iN
  have hsub : (∫ ξ, (-1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫ + ‖N ξ‖ ^ 2) ∂(sphereMeasure (𝔼 6)))
      = -1.2 * (0.6 * σ) + (∑ i, c i) / 7 := by
    rw [integral_add ipm iN, integral_const_mul, hp, hNsum]
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2
      = 0.36 + (-1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫ + ‖N ξ‖ ^ 2) := fun ξ => by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, hunorm ξ]
    norm_num; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (integrable_const (0.36 : ℝ)) isum, hsub,
    integral_const, probReal_univ]
  ring

/-- Linearity: `∫ (r f + (g - h)) = r ∫ f + (∫ g - ∫ h)`. -/
theorem integral_lin3 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g j : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hj : Integrable j ν) (r : ℝ) :
    (∫ ξ, (r * f ξ + (g ξ - j ξ)) ∂ν)
      = r * (∫ ξ, f ξ ∂ν) + ((∫ ξ, g ξ ∂ν) - ∫ ξ, j ξ ∂ν) := by
  have hgj : Integrable (fun ξ => g ξ - j ξ) ν := hg.sub hj
  rw [integral_add (hf.const_mul r) hgj, integral_sub hg hj, integral_const_mul]

/-- The retained square identity for the omitted column. -/
theorem integral_pairing_low_eq (hu : IsSmoothLink 6 k u) (T : (𝔼 6) →L[ℝ] 𝔼 6) (β : ℝ) :
    1.2 * (∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 0.36 * (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, ‖N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        - ∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
            ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cq := continuous_sphere_quadratic T
  have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 :=
    (continuous_const.add cq).pow 2
  have cM : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 :=
    ((cu.const_smul (0.6 : ℝ)).sub cN).norm.pow 2
  have hunorm : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u (ξ : 𝔼 6)‖ = 1 := fun ξ =>
    mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  have hMpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2
      = 0.36 - 1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫ + ‖N ξ‖ ^ 2 := fun ξ => by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, hunorm ξ]
    norm_num; ring
  have iNz : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => ‖N (ξ : 𝔼 6)‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cN.norm.pow 2).mul cz)
  have iMz : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cM.mul cz)
  have iz2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cz
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      1.2 * (⟪u (ξ : 𝔼 6), N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      = 0.36 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 + (‖N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
        - ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) := fun ξ => by
    rw [hMpt ξ]; ring
  have key : (∫ ξ, 1.2 * (⟪u (ξ : 𝔼 6), N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      ∂(sphereMeasure (𝔼 6)))
      = 0.36 * (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ((∫ ξ, ‖N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
          - ∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
            ∂(sphereMeasure (𝔼 6))) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_lin3 iz2 iNz iMz 0.36]
  rw [← integral_const_mul, key]; ring

end HarmonicMap
