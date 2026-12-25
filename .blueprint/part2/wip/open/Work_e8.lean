module

public import P2.Work_e6a
public import P2.Work_e6b

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- D8: the mean `β = ∫ ⟨u, b⟩` of an omitted height is controlled by the degree-two part `G`
and the remainder `H` of its splitting: `36 s β² ≤ (E - 6(1 - |ū|²)) (3.276 G + 9.896 H)²`. -/
theorem mean_height_sq_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs0 : 0 < firstHarmonicMass u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hV : ∀ i j, ⟪normalizedHarmonic u (e i), normalizedHarmonic u (e j)⟫
      = if i = j then x i else 0)
    (hx : ∀ i, 0.16 < x i) (hr : ∑ i, 1 / x i ≤ 11.52) {b : 𝔼 k}
    (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0) {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
    (hs : QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) β T h) {G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hH2 : H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    36 * firstHarmonicMass u * β ^ 2
      ≤ (linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2)) * (3.276 * G + 9.896 * H) ^ 2 := by
  have hUc := hu.contDiffOn
  have hxpos : ∀ i, 0 < x i := fun i => lt_trans (by norm_num) (hx i)
  set σ : ℝ := √(firstHarmonicMass u) with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hs0
  have hσ2 : σ ^ 2 = firstHarmonicMass u := Real.sq_sqrt hs0.le
  have hsqx : ∀ i, √(x i) * √(x i) = x i := fun i => Real.mul_self_sqrt (hxpos i).le
  have hsqxpos : ∀ i, 0 < √(x i) := fun i => Real.sqrt_pos.mpr (hxpos i)
  have hinvx : ∀ i, (√(x i))⁻¹ * x i = √(x i) := fun i => by
    rw [mul_comm, ← div_eq_mul_inv, Real.div_sqrt]
  set c : Fin 7 → 𝔼 k := fun i => (√(x i))⁻¹ • normalizedHarmonic u (e i) with hcdef
  have hVii : ∀ i, ⟪normalizedHarmonic u (e i), normalizedHarmonic u (e i)⟫ = x i := fun i => by
    rw [hV i i]; simp
  have hcortho : Orthonormal ℝ c := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hcdef]
    simp only [real_inner_smul_left, real_inner_smul_right, hV i j]
    split_ifs with hij
    · subst hij
      rw [show (√(x i))⁻¹ * ((√(x i))⁻¹ * x i) = x i / (√(x i) * √(x i)) from by ring, hsqx i,
        div_self (hxpos i).ne']
    · ring
  have hAV : ∀ v, firstHarmonic u v = σ • normalizedHarmonic u v := fun v => by
    rw [normalizedHarmonic, smul_apply, smul_smul, hσdef, mul_inv_cancel₀ hσpos.ne', one_smul]
  have hVxi : ∀ (i : Fin 7) (ξ : 𝔼 6),
      ⟪normalizedHarmonic u ξ, normalizedHarmonic u (e i)⟫ = x i * ⟪ξ, e i⟫ := fun i ξ => by
    conv_lhs => rw [← e.sum_repr' ξ, map_sum]
    rw [sum_inner]
    simp only [map_smul, real_inner_smul_left, hV _ i, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [real_inner_comm (e i) ξ, mul_comm]
  have hAci : ∀ i, ⟪firstHarmonic u (e i), c i⟫ = σ * √(x i) := fun i => by
    rw [hcdef, hAV (e i), real_inner_smul_left, real_inner_smul_right, hVii i, hinvx i]
  have hAxi : ∀ (i : Fin 7) (ξ : 𝔼 6),
      ⟪firstHarmonic u ξ, c i⟫ = σ * √(x i) * ⟪ξ, e i⟫ := fun i ξ => by
    rw [hcdef, hAV ξ, real_inner_smul_left, real_inner_smul_right, hVxi i ξ,
      show (√(x i))⁻¹ * (x i * ⟪ξ, e i⟫) = √(x i) * ⟪ξ, e i⟫ from by rw [← mul_assoc, hinvx i],
      ← mul_assoc]
  -- D4 for each axis, with the right-hand side simplified
  have hD4 : ∀ i, (∫ ξ, (⟪u ξ, b⟫ : ℝ) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
        ∂(sphereMeasure (𝔼 6)))
      = σ * √(x i) * ∫ ξ, (⟪u ξ, b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
          ∂(sphereMeasure (𝔼 6)) := fun i => by
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (⟪u (ξ : 𝔼 6), b⟫ : ℝ) * (2 * ⟪firstHarmonic u (e i), c i⟫
          - 8 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪firstHarmonic u (ξ : 𝔼 6), c i⟫)
        = σ * √(x i) * ((⟪u (ξ : 𝔼 6), b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)) := fun ξ => by
      rw [hAci i, hAxi i (ξ : 𝔼 6)]; ring
    rw [height_commutator_eq hu hharm hb1 (e i) (c i), ← integral_const_mul,
      integral_congr_ae (Filter.Eventually.of_forall hpt)]
  -- continuity of `y = ⟨u, b⟩`
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), b⟫ : ℝ) :=
    (continuous_sphere_restrict hUc.continuousOn).inner continuous_const
  have hfint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u (ξ : 𝔼 6), b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)) (sphereMeasure (𝔼 6)) := fun i =>
    integrable_sphere_of_continuous 6 _ (cy.mul (continuous_const.sub (continuous_const.mul
      ((continuous_subtype_val.inner continuous_const).pow 2))))
  have hyint : (∫ ξ, (⟪u (ξ : 𝔼 6), b⟫ : ℝ) ∂(sphereMeasure (𝔼 6))) = β := by
    have icq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_sphere_quadratic T)
    have ich : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_sphere_restrict hs.smooth.continuousOn)
    have iβq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β + (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ))
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.add (continuous_sphere_quadratic T))
    have heq : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), b⟫ : ℝ))
        =ᵐ[sphereMeasure (𝔼 6)] fun ξ => β + ⟪(ξ : 𝔼 6), T ξ⟫ + h (ξ : 𝔼 6) :=
      Filter.Eventually.of_forall fun ξ => hs.eq (ξ : 𝔼 6)
    rw [integral_congr_ae heq, integral_add iβq ich,
      integral_add (integrable_const β) icq, integral_const, hs.mean, hs.rest_zero]
    simp
  have hsumf : ∑ i, (∫ ξ, (⟪u (ξ : 𝔼 6), b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
      ∂(sphereMeasure (𝔼 6))) = 6 * β := by
    rw [← integral_finsetSum _ (fun i _ => hfint i)]
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ∑ i, (⟪u (ξ : 𝔼 6), b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) = 6 * ⟪u (ξ : 𝔼 6), b⟫ :=
      fun ξ => by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum, e.sum_sq_inner_left (ξ : 𝔼 6),
        mem_sphere_zero_iff_norm.mp ξ.2]
      norm_num; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, hyint]
  -- continuity of the residual bracket for each axis
  have cbri : ∀ i, Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u (ξ : 𝔼 6)⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) (ξ : 𝔼 6) (e i) :=
      fun i => by
    have cρi : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪c i, linkResidual u (ξ : 𝔼 6)⟫ : ℝ) :=
      continuous_sphere_restrict (contDiffOn_homExt_inner_linkResidual hUc (c i)).continuousOn
    have cDρi : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) (ξ : 𝔼 6) (e i) :=
      (contDiffOn_conformalField (contDiffOn_homExt_inner_linkResidual hUc (c i))
        (e i)).continuousOn.comp_continuous continuous_subtype_val
        fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
    exact ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul cρi).sub
      (continuous_const.mul cDρi)
  have hEmfnn : ∀ i, 0 ≤ 8 * residualMass u (c i) + residualExcess u (c i) := fun i =>
    add_nonneg (mul_nonneg (by norm_num) (residualMass_nonneg (c i)))
      (residualExcess_nonneg hUc (c i))
  have hEnn : 0 ≤ ∑ i, (8 * residualMass u (c i) + residualExcess u (c i)) :=
    Finset.sum_nonneg fun i _ => hEmfnn i
  have hD5 : ∑ i, (8 * residualMass u (c i) + residualExcess u (c i))
      ≤ linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2) := sum_residual_frame_le hu hharm hcortho
  -- `t_i = alin_i + brest_i`
  have t_split : ∀ i, (∫ ξ, (⟪u ξ, b⟫ : ℝ) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
        ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
          ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, h ξ * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
        ∂(sphereMeasure (𝔼 6)) := fun i => by
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (⟪u (ξ : 𝔼 6), b⟫ : ℝ) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
          - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) (ξ : 𝔼 6) (e i))
        = (β + ⟪(ξ : 𝔼 6), T ξ⟫) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
            - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) (ξ : 𝔼 6) (e i))
          + h (ξ : 𝔼 6) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
            - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) (ξ : 𝔼 6) (e i)) :=
      fun ξ => by rw [hs.eq (ξ : 𝔼 6)]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (integrable_sphere_of_continuous 6
        (fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫)
          * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
            - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) (ξ : 𝔼 6) (e i)))
        ((continuous_const.add (continuous_sphere_quadratic T)).mul (cbri i)))
      (integrable_sphere_of_continuous 6
        (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6)
          * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
            - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) (ξ : 𝔼 6) (e i)))
        ((continuous_sphere_restrict hs.smooth.continuousOn).mul (cbri i)))]
  -- `∑ ‖T eᵢ‖² = (63/2) G²`
  have hTEsum : ∑ i, ‖T (e i)‖ ^ 2 = 63 / 2 * G ^ 2 := by
    have hq := hs.integral_quadratic_sq e
    rw [← hG2] at hq; linarith
  -- the two Cauchy–Schwarz sums
  have hSa : (∑ i, (√(x i))⁻¹
      * ∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
        ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ (∑ i, (8 * residualMass u (c i) + residualExcess u (c i))) * (3.276 * G) ^ 2 := by
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := fun i => 8 * residualMass u (c i) + residualExcess u (c i))
      (g := fun i => 1 / x i * (100 / 198) * (G ^ 2 + 4 / 81 * ‖T (e i)‖ ^ 2))
      (fun i _ => hEmfnn i) (fun i _ => by have := hxpos i; positivity) (fun i _ => ?_)).trans
      (mul_le_mul_of_nonneg_left ?_ hEnn)
    · have hD6a := residual_low_pairing_sq_le hs hUc (c i) (e i)
      rw [show ‖e i‖ ^ 2 = 1 from by rw [e.orthonormal.1 i]; norm_num, one_mul, ← hG2] at hD6a
      rw [mul_pow, inv_pow, Real.sq_sqrt (hxpos i).le]
      calc (x i)⁻¹ * (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
            - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
            ∂(sphereMeasure (𝔼 6))) ^ 2
          ≤ (x i)⁻¹ * (100 / 18 * (8 * residualMass u (c i) + residualExcess u (c i))
            * ((G ^ 2 + 4 / 81 * ‖T (e i)‖ ^ 2) / 11)) :=
            mul_le_mul_of_nonneg_left hD6a (inv_nonneg.mpr (hxpos i).le)
        _ = (8 * residualMass u (c i) + residualExcess u (c i))
            * (1 / x i * (100 / 198) * (G ^ 2 + 4 / 81 * ‖T (e i)‖ ^ 2)) := by rw [one_div]; ring
    · have hxinv : ∀ i, 1 / x i ≤ 6.25 := fun i => by
        rw [div_le_iff₀ (hxpos i)]; nlinarith [hx i]
      have hdist : ∑ i, 1 / x i * (100 / 198) * (G ^ 2 + 4 / 81 * ‖T (e i)‖ ^ 2)
          = 100 / 198 * G ^ 2 * (∑ i, 1 / x i)
            + 100 / 198 * (4 / 81) * (∑ i, 1 / x i * ‖T (e i)‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hdist]
      have hTEb : ∑ i, 1 / x i * ‖T (e i)‖ ^ 2 ≤ 6.25 * (63 / 2 * G ^ 2) := by
        rw [← hTEsum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hxinv i) (sq_nonneg _)
      have h1 : 100 / 198 * G ^ 2 * (∑ i, 1 / x i) ≤ 100 / 198 * G ^ 2 * 11.52 :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      have h2 : 100 / 198 * (4 / 81) * (∑ i, 1 / x i * ‖T (e i)‖ ^ 2)
          ≤ 100 / 198 * (4 / 81) * (6.25 * (63 / 2 * G ^ 2)) :=
        mul_le_mul_of_nonneg_left hTEb (by norm_num)
      nlinarith [h1, h2, sq_nonneg G]
  have hSb : (∑ i, (√(x i))⁻¹
      * ∫ ξ, h ξ * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
        ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ (∑ i, (8 * residualMass u (c i) + residualExcess u (c i))) * (9.896 * H) ^ 2 := by
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := fun i => 8 * residualMass u (c i) + residualExcess u (c i))
      (g := fun i => 1 / x i * (17 / 2) * H ^ 2)
      (fun i _ => hEmfnn i) (fun i _ => by have := hxpos i; positivity) (fun i _ => ?_)).trans
      (mul_le_mul_of_nonneg_left ?_ hEnn)
    · have hD6b := residual_rest_pairing_sq_le hs.smooth hUc (c i) (e.orthonormal.1 i)
      rw [← hH2] at hD6b
      rw [mul_pow, inv_pow, Real.sq_sqrt (hxpos i).le]
      calc (x i)⁻¹ * (∫ ξ, h ξ * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
            - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
            ∂(sphereMeasure (𝔼 6))) ^ 2
          ≤ (x i)⁻¹ * (17 / 2 * (8 * residualMass u (c i) + residualExcess u (c i)) * H ^ 2) :=
            mul_le_mul_of_nonneg_left hD6b (inv_nonneg.mpr (hxpos i).le)
        _ = (8 * residualMass u (c i) + residualExcess u (c i)) * (1 / x i * (17 / 2) * H ^ 2) := by
            rw [one_div]; ring
    · have hxinv : ∀ i, 1 / x i ≤ 6.25 := fun i => by
        rw [div_le_iff₀ (hxpos i)]; nlinarith [hx i]
      have hdist : ∑ i, 1 / x i * (17 / 2) * H ^ 2 = 17 / 2 * H ^ 2 * (∑ i, 1 / x i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hdist]
      have h1 : 17 / 2 * H ^ 2 * (∑ i, 1 / x i) ≤ 17 / 2 * H ^ 2 * 11.52 :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      nlinarith [h1, sq_nonneg H]
  -- the identity `∑ (√xᵢ)⁻¹ tᵢ = 6 σ β`
  have hid : (∑ i, (√(x i))⁻¹
        * ∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
          - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
          ∂(sphereMeasure (𝔼 6)))
      + (∑ i, (√(x i))⁻¹
        * ∫ ξ, h ξ * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
          - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
          ∂(sphereMeasure (𝔼 6))) = 6 * σ * β := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i, (√(x i))⁻¹
          * ∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
            - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
            ∂(sphereMeasure (𝔼 6))
        + (√(x i))⁻¹
          * ∫ ξ, h ξ * (6 * ⟪(ξ : 𝔼 6), e i⟫ * ⟪c i, linkResidual u ξ⟫
            - 2 * fderiv ℝ (homExt fun ζ => (⟪c i, linkResidual u ζ⟫ : ℝ)) ξ (e i))
            ∂(sphereMeasure (𝔼 6))
        = σ * ∫ ξ, (⟪u ξ, b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) :=
      fun i => by
      rw [← mul_add, ← t_split i, hD4 i,
        show (√(x i))⁻¹ * (σ * √(x i) * ∫ ξ, (⟪u ξ, b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
          ∂(sphereMeasure (𝔼 6)))
            = σ * ∫ ξ, (⟪u ξ, b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
              ∂(sphereMeasure (𝔼 6)) from by
          rw [show σ * √(x i) * (∫ ξ, (⟪u ξ, b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
            ∂(sphereMeasure (𝔼 6)))
              = √(x i) * (σ * ∫ ξ, (⟪u ξ, b⟫ : ℝ) * (2 - 8 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
                ∂(sphereMeasure (𝔼 6))) from by ring, ← mul_assoc,
            inv_mul_cancel₀ (hsqxpos i).ne', one_mul]]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, hsumf]; ring
  -- combine
  have hcomb := sq_add_le_of_sq_le hEnn (by positivity) (by positivity) hSa hSb
  rw [hid] at hcomb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD5 (sq_nonneg _))
  rw [show 36 * firstHarmonicMass u * β ^ 2 = (6 * σ * β) ^ 2 from by rw [← hσ2]; ring]
  exact hcomb

end HarmonicMap
