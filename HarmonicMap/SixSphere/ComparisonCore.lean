module

public import HarmonicMap.SixSphere.CorePieces
public import HarmonicMap.SixSphere.TestEstimate

/-!
# The core inequality of the comparison (E.12)

`main.tex` lines 1404–1675. For a test with a diagonal correction, without stability and without a
sign for (E.B1) or for the trace, the right-hand side `Core.sum` of the comparison, the reserve of
the odd part and the diagonal terms are at most the left side of (E.B1) minus the weighted trace.
It is used for the plain tests of II.3 and for the tests of II.5 and II.D.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- A test with `x_i p_i = η (1 - x_i)` has a correction without pairing with the link. -/
theorem integral_correction_oddPart (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {T : TestCoeffs} (hp : ∑ i, x i * T.p i = 0) :
    ∫ ξ, ⟪corrMap u e T (ξ : 𝔼 6), oddPart u ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0 := by
  obtain ⟨hV, -, -⟩ := normalized_frame hF hs
  have hq : √(firstHarmonicMass u) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cW : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => corrMap u e T ξ :=
    (corrMap u e T).continuous.comp continuous_subtype_val
  have h1 := (integral_inner_clm (d := 6) hu hharm (corrMap u e T) e).1
  have h2 : ∑ i, ⟪firstHarmonic u (e i), corrMap u e T (e i)⟫ = 0 := by
    have h3 : ∀ i, ⟪firstHarmonic u (e i), corrMap u e T (e i)⟫
        = √(firstHarmonicMass u) * (x i * T.p i) := fun i => by
      have h4 : firstHarmonic u (e i) = √(firstHarmonicMass u) • normalizedHarmonic u (e i) := by
        rw [normalizedHarmonic, smul_apply, smul_smul, mul_inv_cancel₀ hq, one_smul]
      rw [h4, corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul,
        real_inner_smul_left, real_inner_smul_right, hV, ite_eq_left rfl]
      ring
    simp only [h3, ← Finset.mul_sum, hp, mul_zero]
  rw [h2, zero_div] at h1
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, corrMap u e T (ξ : 𝔼 6)⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cu.inner cW)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪corrMap u e T (ξ : 𝔼 6), evenPart u ξ⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cW.inner cp)
  have h5 : ∫ ξ, ⟪corrMap u e T (ξ : 𝔼 6), evenPart u ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0 :=
    sphere_integral_eq_zero_of_odd (d := 6)
      (f := fun ξ => (⟪corrMap u e T ξ, evenPart u ξ⟫ : ℝ)) fun ξ => by
      rw [evenPart_neg, map_neg, inner_neg_left]
  have h6 : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪corrMap u e T (ξ : 𝔼 6), oddPart u ξ⟫ : ℝ))
      = fun ξ : sphere (0 : 𝔼 6) 1 => ⟪u ξ, corrMap u e T (ξ : 𝔼 6)⟫
        - ⟪corrMap u e T (ξ : 𝔼 6), evenPart u ξ⟫ := by
    funext ξ
    rw [real_inner_comm (corrMap u e T (ξ : 𝔼 6)), ← inner_sub_right,
      ← evenPart_add_oddPart (u := u) (ξ : 𝔼 6), add_sub_cancel_left]
  rw [h6, integral_sub i1 i2, h1, h5, sub_zero]

/-- The absorption of the mean (`main.tex` lines 1568–1650 and 2077–2108). -/
theorem core_mean (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hd : spread x ≤ 1.35) {T : TestCoeffs} {P : CoreParams}
    (hK : (Core.mk T P (sixHarmonics u x)).Admissible u e)
    (hW0 : 0 < (Core.mk T P (sixHarmonics u x)).W)
    (hY0 : 0 ≤ 2 * P.β * T.c * T.Yc)
    (hCQ : 0 ≤ P.C * (angularDefect u x + 18 * cubicTail u)) :
    (Core.mk T P (sixHarmonics u x)).Lc * ((∫ ξ, ⟪u ξ, sphereAverage u⟫
              * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
                / √(firstHarmonicMass u) - ‖sphereAverage u‖ ^ 2)
        + 28 * (Core.mk T P (sixHarmonics u x)).G * lengthMean x
            * ⟪sphereAverage u, weightedEvenMean u⟫
        + (Core.mk T P (sixHarmonics u x)).W * weightedPair u 0
        + 2 * P.β * T.c * T.Yc * ((∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, corrMap u e T (ξ : 𝔼 6)⟫
              ∂(sphereMeasure (𝔼 6))) / √(firstHarmonicMass u))
      ≤ P.κ * ((linkEnergy u - 6) * (sixHarmonics u x).R₀) * ‖sphereAverage u‖ ^ 2
        + (Core.mk T P (sixHarmonics u x)).Lc ^ 2 * (sixHarmonics u x).vStar / (32 * P.κ)
          * (P.C * (angularDefect u x + 18 * cubicTail u))
        + P.σ * ‖sphereAverage u‖ ^ 2
        + P.Vc * ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have ht0 : 0 < linkEnergy u - 6 := by linarith
  obtain ⟨hV, hx, hsum⟩ := normalized_frame hF hs
  have hq : 0 < √(firstHarmonicMass u) := Real.sqrt_pos.mpr hs
  have hp : ∑ i, x i * T.p i = 0 := by
    have h1 : ∀ i, x i * T.p i = P.η * (1 - x i) := hK.diag
    simp only [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
    norm_num
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  obtain ⟨Vφ, hV0, hV1, hV2⟩ := hK.variance
  -- the three pairings
  have h1 := sq_mean_harmonic_pairing_le hu hharm hF hs ht hd hK.C_moment
  have h2 := sq_mean_pairing_le hu hF hs (Core.mk T P (sixHarmonics u x)).rφ
  have h3 := sq_mean_linear_pairing_le hu hharm hF hs ht hd (corrMap u e T)
    (integral_correction_oddPart hu hharm hF hs hp)
  rw [(weighted_degree_zero hu hF hs).2.1] at h2
  have hpair : ∀ W : (𝔼 6) →L[ℝ] 𝔼 k,
      ⟪sphereAverage u, ∫ ξ, ⟪W (ξ : 𝔼 6), u ξ⟫ • u ξ ∂(sphereMeasure (𝔼 6))⟫
        = ∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, W (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)) := fun W => by
    have cW : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => W ξ :=
      W.continuous.comp continuous_subtype_val
    have cWu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪W (ξ : 𝔼 6), u ξ⟫ : ℝ) := cW.inner cu
    have hi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪W (ξ : 𝔼 6), u ξ⟫ : ℝ) • u ξ)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cWu.smul cu)
    rw [← integral_inner hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right, real_inner_comm (sphereAverage u), real_inner_comm (W _)]
    ring
  have hTp : ∫ ξ, ‖corrMap u e T (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = T.correction x / 7 := by
    rw [integral_normSq_clm (d := 6) (corrMap u e T) e, TestCoeffs.correction]
    norm_num
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq, hV, ite_eq_left rfl]
    ring
  rw [hpair, hTp] at h3
  rw [inner_sub_right, inner_sub_right, hpair, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h1
  -- the mass of `p - ū`
  obtain ⟨-, -, r3, -, -, r6, r7⟩ := reducedScalar_relations hu x hs ht
  have hP0 : 0 ≤ ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  have hPv : 8 * (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ (linkEnergy u - 6) * (sixHarmonics u x).R₀ * (sixHarmonics u x).vStar := by
    rw [mul_assoc, r3, (evenPart_mean hu).2]
    linarith
  have hTp0 : 0 ≤ T.correction x := by
    rw [TestCoeffs.correction]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
  have hr2 : ((√(firstHarmonicMass u))⁻¹) ^ 2 = 1 / firstHarmonicMass u := by
    rw [inv_pow, Real.sq_sqrt hs.le, one_div]
  have hB : 0 ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  have key := mean_absorption (L := (Core.mk T P (sixHarmonics u x)).Lc) hB hP0 hs hr2 hK.κ_pos
    hK.σ_pos (mul_pos ht0 r7) hW0.le hY0 hCQ hV0 hTp0 hPv (h1.trans (le_of_eq (by ring)))
    (h2.trans (mul_le_mul_of_nonneg_right hV1 (mul_nonneg hB hP0))) h3 hV2
  refine le_trans (le_of_eq ?_) key
  have hrφ : (Core.mk T P (sixHarmonics u x)).rφ * (2 * (Core.mk T P (sixHarmonics u x)).W)
      = 28 * (Core.mk T P (sixHarmonics u x)).G * lengthMean x
        + (Core.mk T P (sixHarmonics u x)).Lc * lengthWeight (firstHarmonicMass u) x
          / √(firstHarmonicMass u) := div_mul_cancel₀ _ (by positivity)
  have hrs : (√(firstHarmonicMass u))⁻¹ * √(firstHarmonicMass u) = 1 := inv_mul_cancel₀ hq.ne'
  simp only [div_eq_mul_inv] at hrφ ⊢
  generalize (√(firstHarmonicMass u))⁻¹ = r at *
  generalize ⟪sphereAverage u, weightedEvenMean u⟫ = pω at *
  linear_combination (-pω) * hrφ
    + (Core.mk T P (sixHarmonics u x)).Lc * ‖sphereAverage u‖ ^ 2 * hrs

/-- The pairing of `f = V · ū` with `u · V` in terms of `u - ū`. -/
theorem integral_slope_split (hu : IsSmoothLink 6 k u) :
    ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
        * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))
      = (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
          * ⟪u ξ - sphereAverage u, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ : ℝ) := cV.inner continuous_const
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cf.pow 2)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
        * ⟪u ξ - sphereAverage u, normalizedHarmonic u (ξ : 𝔼 6)⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cf.mul ((cu.sub continuous_const).inner cV))
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [inner_sub_left, real_inner_comm (normalizedHarmonic u (ξ : 𝔼 6)) (sphereAverage u)]
  ring

/-- The left side of (E.B1), multiplied by `t`. -/
theorem stressSum_mul : (linkEnergy u - 6) * stressSum (sixHarmonics u x)
    = (linkEnergy u - 6) * (-0.66 + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z)
        * (sixHarmonics u x).m
      + 0.02 * spread x * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
      - (0.10 + 0.13 * (x 0 - 1)) * (sixHarmonics u x).rOdd
      + 0.36 * (sixHarmonics u x).deltaPhi
      + ∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * (sixHarmonics u x).q (2 * i)
        + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
            - 2.1) * (sixHarmonics u x).M (2 * i)
        + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i))) := rfl

/-- **The core inequality** (`main.tex` lines 1404–1675 and 2040–2120). -/
theorem core_comparison (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.35)
    {T : TestCoeffs} {P : CoreParams}
    (hK : (Core.mk T P (sixHarmonics u x)).Admissible u e) :
    (Core.mk T P (sixHarmonics u x)).sum (fun j => contractionCost u j / (linkEnergy u - 6))
      + P.β * (5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T) / (linkEnergy u - 6)
      + P.β * P.η * (5 * T.ρ * (1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m)
          + 2 * T.a * (T.r - 1) * ((sixHarmonics u x).m
            - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
    ≤ stressSum (sixHarmonics u x) - P.β * testTrace u e x T / (linkEnergy u - 6) := by
  have ht0 : 0 < linkEnergy u - 6 := by linarith
  have ht0' : linkEnergy u - 6 ≠ 0 := ht0.ne'
  obtain ⟨-, hx, -⟩ := normalized_frame hF hs
  obtain ⟨A1, -, -, -⟩ := angular_energy_estimates hu hharm hF hs ht
  obtain ⟨-, I2, -, -, I5⟩ := angular_inverse_estimates hu hharm hF hs ht hd
  obtain ⟨-, I2b⟩ := I2 P.C hK.C_moment
  obtain ⟨-, -, E3, -, -, -, -, -, E9⟩ := exterior_product_estimates hu hharm hF hs ht
  obtain ⟨L1, L2⟩ := even_length_integrals hu hF hs ht (hx 0)
  obtain ⟨-, hμ0, hμ1⟩ := lengthMean_mem hF hs
  have hr : 2 ≤ T.r := hK.r_ge
  have hβ : 0 < P.β := hK.β_pos
  have hG : 0 < (Core.mk T P (sixHarmonics u x)).G := hK.G_pos
  -- signs
  have hL : 0 ≤ (Core.mk T P (sixHarmonics u x)).L₀ := by
    refine mul_nonneg hβ.le ?_
    change 0 ≤ (T.r - 1) * T.a ^ 2 / 5
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
  have hJ : 0 ≤ (Core.mk T P (sixHarmonics u x)).JStar := by linarith [hK.L₀_le]
  have hW0 : 0 < (Core.mk T P (sixHarmonics u x)).W := by rw [Core.W]; positivity
  have hY0 : 0 ≤ 2 * P.β * T.c * T.Yc := by
    refine mul_nonneg (mul_nonneg (by positivity) hK.c_nonneg) ?_
    rw [TestCoeffs.Yc]
    exact mul_nonneg (by norm_num) (by linarith)
  have hC : 0 < P.C := by
    obtain ⟨η, -, hη, -, -, -, -, h1, -⟩ := hK.C_moment
    have h2 : 0 < 18 * firstHarmonicMass u * P.C := lt_of_lt_of_le (by linarith) h1
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h2
  have hPP : 0 ≤ evenContractionMass u := integral_nonneg fun ξ => sq_nonneg _
  have hCQ := hPP.trans I2b
  -- the trace
  have h_tr := mul_le_mul_of_nonneg_left (test_trace_le hu hharm hF hs ht hr hK.a_nonneg hK.add_eq
    hK.Dp_ne hK.η_nonneg hK.diag hK.mix hK.cross hK.linear hK.reciprocal) hβ.le
  -- the estimates
  have c5 : ‖∫ ξ, ‖normalizedHarmonic u (ξ : 𝔼 6)‖ • evenPart u ξ ∂(sphereMeasure (𝔼 6))‖ ^ 2
      = lengthMean x ^ 2 * ‖sphereAverage u‖ ^ 2
        + 2 * lengthMean x * ⟪sphereAverage u, weightedEvenMean u⟫ + ‖weightedEvenMean u‖ ^ 2 := by
    rw [integral_length_smul_evenPart hu hF hs, @norm_add_sq_real, norm_smul, mul_pow,
      real_inner_smul_left, Real.norm_eq_abs, sq_abs]
    ring
  have c15 : 14 * ‖weightedEvenMean u‖ ^ 2 ≤ (linkEnergy u - 6) * (1.2 * (sixHarmonics u x).θ
      * (sixHarmonics u x).q 2 + 21 * lengthVariance x 1 * (sixHarmonics u x).U) := by
    rw [div_le_iff₀ ht0] at I5
    linarith
  have cq : degreeMass u 2 = (linkEnergy u - 6) * (sixHarmonics u x).q 2 := by
    rw [sixHarmonics_q (by norm_num), mul_div_cancel₀ _ ht0']
  have cP : ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (linkEnergy u - 6) * ((sixHarmonics u x).q 2 + (sixHarmonics u x).U) := by
    rw [mul_add, ← cq, (reducedScalar_relations hu x hs ht).2.1, (evenPart_mean hu).2]
    ring
  have cp2 : ∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = ‖sphereAverage u‖ ^ 2
      + ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [(evenPart_mean hu).2]; ring
  have cQ₂ : (Core.mk T P (sixHarmonics u x)).Q₂ = 2.4 - 10 * (Core.mk T P (sixHarmonics u x)).H
      + 8 * (Core.mk T P (sixHarmonics u x)).G + (Core.mk T P (sixHarmonics u x)).JStar
      + (Core.mk T P (sixHarmonics u x)).L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - (sixHarmonics u x).θ) * (9 + 8 * (Core.mk T P (sixHarmonics u x)).G
        + (Core.mk T P (sixHarmonics u x)).JStar
        + (Core.mk T P (sixHarmonics u x)).L₀ * (36.25 + 12.5 / 18))
      - (1.2 * (Core.mk T P (sixHarmonics u x)).G + 4 * (Core.mk T P (sixHarmonics u x)).JStar / 9
        - 5 * (Core.mk T P (sixHarmonics u x)).L₀ / 9
        + 14 / 9 * ((Core.mk T P (sixHarmonics u x)).Dm - P.Dm')) * (sixHarmonics u x).θ := by
    have n2 : nuDegree 2 = 18 := by norm_num [nuDegree]
    rw [Core.Q₂, Comparison.Wj, n2]
    rfl
  have cmc : (Core.mk T P (sixHarmonics u x)).meanCoeff * ‖sphereAverage u‖ ^ 2
      = (-24 * (Core.mk T P (sixHarmonics u x)).H - 1.8 - 6 * (Core.mk T P (sixHarmonics u x)).G
          + 61.25 * (Core.mk T P (sixHarmonics u x)).L₀) * ‖sphereAverage u‖ ^ 2
        + P.β * (‖sphereAverage u‖ ^ 2 * (2 * T.c * (T.Pc * T.C₁ / T.Dp (linkEnergy u - 6))
            - 6.25 * T.c ^ 2 * (1 + T.r * (sixHarmonics u x).w)
            + T.Pc ^ 2 * T.c ^ 2 * (sixHarmonics u x).z * (sixHarmonics u x).eStar
              / T.Dp (linkEnergy u - 6)))
        - (Core.mk T P (sixHarmonics u x)).Lc * ‖sphereAverage u‖ ^ 2 := by
    have h1 : (sixHarmonics u x).t = linkEnergy u - 6 := rfl
    rw [Core.meanCoeff, Core.Lc, h1]
    ring
  have c8 := core_slopes hu hF hs T (Af := (Core.mk T P (sixHarmonics u x)).Af) (β := P.β)
    (Q := P.DF - 26.25 * (Core.mk T P (sixHarmonics u x)).L₀ - P.Dm') (CZ := P.CZ)
    (k₁ := P.β * T.ℓ * T.K₁ + P.Dm') (Amin := hK.quad.choose) (ω' := hK.quad.choose_spec.choose)
    hK.quad.choose_spec.choose_spec.1 hK.quad.choose_spec.choose_spec.2.1
    hK.quad.choose_spec.choose_spec.2.2.1 hK.quad.choose_spec.choose_spec.2.2.2.1
    hK.quad.choose_spec.choose_spec.2.2.2.2
  have cAf : (Core.mk T P (sixHarmonics u x)).Af = P.β * (2 * T.Tf * T.ℓ - P.Df * T.ℓ ^ 2
      - T.Yc * T.c ^ 2) - 35 * (Core.mk T P (sixHarmonics u x)).L₀ - P.Dm' := rfl
  rw [cAf] at c8
  have cdm := loweredMass_two_eq hu
  rw [L1] at A1 L2
  rw [L2] at E9
  have csp := integral_slope_split hu
  -- the names of the pairings
  obtain ⟨F, hFd⟩ : ∃ F, F = ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
      ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨gD, hgD⟩ : ∃ gD, gD = ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
      * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨Up, hUp⟩ : ∃ Up, Up = ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
      * ⟪sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨gZ, hgZ⟩ : ∃ gZ, gZ = ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
      * ⟪u ξ - sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  have c6 := core_series hu hharm hF hs ht (hx 0) (Core.mk T P (sixHarmonics u x)) rfl
  have c16 := core_mean hu hharm hF hs ht hd hK hW0 hY0 hCQ
  rw [← csp, ← hFd, ← hgD, ← hUp, ← hgZ] at h_tr
  rw [← hFd, ← hgD, ← hUp, ← hgZ] at c8
  rw [← hFd, ← hgD] at cdm
  rw [← hFd] at c6
  obtain ⟨sl, hsl⟩ : ∃ sl, sl = (2 * T.Tf * T.ℓ - P.Df * T.ℓ ^ 2) * F + 2 * T.ℓ * T.K₁ * gD
      + 24.5 * T.ℓ * T.r * Up + 2 * T.ℓ * T.KZ * gZ := ⟨_, rfl⟩
  have c8' : 0 ≤ (P.β * (sl - T.Yc * T.c ^ 2 * F) - 35 * (Core.mk T P (sixHarmonics u x)).L₀ * F
      - P.Dm' * F + 2 * P.Dm' * gD)
      + (P.DF - 26.25 * (Core.mk T P (sixHarmonics u x)).L₀ - P.Dm')
        * firstHarmonicMass (evenContraction u)
      + P.CZ * ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    refine c8.trans (le_of_eq ?_)
    rw [hsl]
    ring
  have hcol := core_collect (cD := P.cD) (cE := P.cE) hG.le hL hJ
    (sq_nonneg ‖sphereAverage u‖) hμ0 hμ1 hC hK.paid rfl rfl
    cQ₂ cmc A1 E3 E9 c5 c15 c6 (theta_mul_mass hF hs ht (hx 0)) cq
    (core_degree_two hu hharm hF hs ht hL hK.L₀_le hK.Dm'_le) cdm
    c8'
    (core_projections hu hharm hF hs ht (Core.mk T P (sixHarmonics u x)) rfl hK.DH_le) c16 I2b
    (core_mean_series hu hF hs ht (hx 0)) cp2 cP
  have hkE : (sixHarmonics u x).kE + (sixHarmonics u x).deltaPhi
      = 1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m := by
    have h1 : (1 + (sixHarmonics u x).w) * (sixHarmonics u x).s = 1 := by
      change (1 + (1 - firstHarmonicMass u) / firstHarmonicMass u) * firstHarmonicMass u = 1
      field_simp
      ring
    have h2 : (sixHarmonics u x).s ≠ 0 := hs.ne'
    have h3 : (sixHarmonics u x).m / (sixHarmonics u x).s
        = (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m := by
      rw [div_eq_iff h2]
      linear_combination (-(sixHarmonics u x).m) * h1
    rw [SixHarmonics.deltaPhi, h3]
    ring
  have hB : (linkEnergy u - 6) * (sixHarmonics u x).eStar = ‖sphereAverage u‖ ^ 2 :=
    mul_div_cancel₀ _ ht0'
  obtain ⟨jV, hjV⟩ : ∃ jV, jV = (∫ ξ, ⟪u ξ, sphereAverage u⟫
      * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
        / √(firstHarmonicMass u) := ⟨_, rfl⟩
  obtain ⟨jZ, hjZ⟩ : ∃ jZ, jZ = (∫ ξ, ⟪u ξ, sphereAverage u⟫
      * ⟪u ξ, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
        / √(firstHarmonicMass u) := ⟨_, rfl⟩
  rw [← hjV, ← hjZ] at hcol h_tr
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = ∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  rw [← hp2] at hcol h_tr
  have hS := stressSum_mul (u := u) (x := x)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6)
        * (sixHarmonics u x).q (2 * i)
      + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
          - 2.1) * (sixHarmonics u x).M (2 * i)
      + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)) := ⟨_, rfl⟩
  rw [← hS₁] at hcol hS
  have htr' : P.β * ((linkEnergy u - 6) * ((Core.mk T P (sixHarmonics u x)).F₀
        - (Core.mk T P (sixHarmonics u x)).F₁ * (sixHarmonics u x).m
        + ((T.L + 0.8 * T.A' * (sixHarmonics u x).z + 4.8 * T.A' * ((sixHarmonics u x).w
          + (sixHarmonics u x).z / 18) + T.T₀ * spread x) / 18 + T.α * P.ρ₁)
          * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
        + T.T₀ * (sixHarmonics u x).deltaPhi)
      + T.A' * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u)
      + T.h₀ * (wedgeDefect u / firstHarmonicMass u)
      + (5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T - P.cD * evenContractionMass u
        - P.cE * p2)
      + (linkEnergy u - 6) * P.η * (5 * T.ρ * (sixHarmonics u x).kE + 2 * T.a * (T.r - 1)
        * ((sixHarmonics u x).m - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
      + ‖sphereAverage u‖ ^ 2 * (2 * T.c * (T.Pc * T.C₁ / T.Dp (linkEnergy u - 6))
        - 6.25 * T.c ^ 2 * (1 + T.r * (sixHarmonics u x).w)
        + T.Pc ^ 2 * T.c ^ 2 * (sixHarmonics u x).z * (sixHarmonics u x).eStar
          / T.Dp (linkEnergy u - 6)) - T.Yc * T.c ^ 2 * F
      - 2 * T.c * T.Yc * (T.a * jV + jZ) + sl) ≤ P.β * -testTrace u e x T := by
    refine le_trans (le_of_eq ?_) h_tr
    congr 1
    rw [hsl]
    dsimp only [Core.F₀, Core.F₁]
    ring
  have key := core_final (t := linkEnergy u - 6) (β := P.β) (η := P.η) (ρ := T.ρ) (T₀ := T.T₀)
    (A' := T.A') (h₀ := T.h₀) (Yc := T.Yc) (a := T.a) (c := T.c)
    (BS := (T.L + 0.8 * T.A' * (sixHarmonics u x).z + 4.8 * T.A' * ((sixHarmonics u x).w
      + (sixHarmonics u x).z / 18) + T.T₀ * spread x) / 18 + T.α * P.ρ₁)
    (F₀ := (Core.mk T P (sixHarmonics u x)).F₀) (F₁ := (Core.mk T P (sixHarmonics u x)).F₁)
    (m := (sixHarmonics u x).m)
    (M := 0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z) (d₀ := spread x) (X := x 0)
    (kδ := (sixHarmonics u x).deltaPhi) (kE := (sixHarmonics u x).kE)
    (wz := 1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z)) (rO := (sixHarmonics u x).rOdd)
    (R₁ := (31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u)
    (R₂ := wedgeDefect u / firstHarmonicMass u)
    (Xd := 5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T)
    (Yd := 2 * T.a * (T.r - 1) * ((sixHarmonics u x).m
      - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
    (PP := evenContractionMass u) (p2 := p2) (cD := P.cD) (cE := P.cE)
    (mt := ‖sphereAverage u‖ ^ 2 * (2 * T.c * (T.Pc * T.C₁ / T.Dp (linkEnergy u - 6))
      - 6.25 * T.c ^ 2 * (1 + T.r * (sixHarmonics u x).w)
      + T.Pc ^ 2 * T.c ^ 2 * (sixHarmonics u x).z * (sixHarmonics u x).eStar
        / T.Dp (linkEnergy u - 6)))
    (F := F) (jV := jV) (jZ := jZ) (sl := sl) (tr := testTrace u e x T)
    (S := stressSum (sixHarmonics u x))
    (total := (Core.mk T P (sixHarmonics u x)).sum
      (fun j => contractionCost u j / (linkEnergy u - 6)))
    (G := (Core.mk T P (sixHarmonics u x)).G) (H := (Core.mk T P (sixHarmonics u x)).H)
    (L₀ := (Core.mk T P (sixHarmonics u x)).L₀) (J := (Core.mk T P (sixHarmonics u x)).JStar)
    (Lc := (Core.mk T P (sixHarmonics u x)).Lc) rfl rfl rfl rfl rfl rfl
    (S₁ := S₁) (hcol.trans (le_of_eq (by ring))) htr' hS
    (by
      have hxD : (sixHarmonics u x).x = x := rfl
      have htD : (sixHarmonics u x).t = linkEnergy u - 6 := rfl
      rw [Core.sum]
      dsimp only
      rw [hxD, htD]
      linear_combination ((Core.mk T P (sixHarmonics u x)).meanCoeff
        - P.κ * (linkEnergy u - 6) * (sixHarmonics u x).R₀ - P.σ - P.β * P.cE) * hB)
  rw [hkE] at key
  have h1 : ∀ y : ℝ, y / (linkEnergy u - 6) * (linkEnergy u - 6) = y := fun y =>
    div_mul_cancel₀ y ht0'
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))) ht0
  · linear_combination h1 (P.β * (5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T))
  · linear_combination h1 (P.β * testTrace u e x T)

/-- The series over the degrees `j ≥ 4` in the core inequality converge. -/
theorem summable_core_terms (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    Summable (fun i : ℕ => sphericalEigenvalue 6 (2 * i + 4) * (sixHarmonics u x).q (2 * i + 4)) ∧
    ∀ K : Core, K.D = sixHarmonics u x → Summable fun i : ℕ =>
      K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4) := by
  obtain ⟨-, hx, -⟩ := normalized_frame hF hs
  refine ⟨(even_degree_identity (x := x) hu hs ht).2.1, fun K hK => ?_⟩
  have hinj : Function.Injective fun i : ℕ => i + 2 := fun i j h => by simpa using h
  have hl : ∀ i : ℕ, 0 ≤ sphericalEigenvalue 6 (2 * i) := fun i => by
    rw [sphericalEigenvalue]; push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hν : ∀ i : ℕ, 0 ≤ 1 / nuDegree (2 * i) ∧ 1 / nuDegree (2 * i) ≤ 1 := fun i => by
    have h1 : 1 ≤ nuDegree (2 * i) := by
      rw [nuDegree]; push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    exact ⟨by positivity, (div_le_one (by linarith)).mpr h1⟩
  have w1 := (summable_even_weight hu hF hs (hx 0)
    (w := fun i => sphericalEigenvalue 6 (2 * i)) (C := 1) fun i => by
      rw [abs_of_nonneg (hl i)]; linarith)
  have w2 := (summable_even_weight hu hF hs (hx 0) (w := fun _ => 1) (C := 1) fun i => by
    rw [abs_one]; linarith [hl i])
  have w3 := (summable_even_weight hu hF hs (hx 0)
    (w := fun i => 1 / nuDegree (2 * i)) (C := 1) fun i => by
      rw [abs_of_nonneg (hν i).1]; linarith [hl i, (hν i).2])
  have w4 := summable_contractionCost hu hharm hF hs ht (hx 0)
  have hs1 := ((((w1.1.mul_left (K.H + 0.3)).add (w2.1.mul_left (-24 * K.H - 1.8 + 8 * K.G
      + K.JStar + 36.25 * K.L₀))).add (w3.1.mul_left (100 * K.L₀))).sub
    (((w1.2.1.mul_left (0.4 - 0.13)).add (w2.2.1.mul_left (2.1 + 0.13 * 24 + 8 * K.G + K.JStar
      + 36.25 * K.L₀))).add (w3.2.1.mul_left (12.5 * K.L₀)))).sub (w4.mul_left (5 * K.L₀))
  refine ((hs1.comp_injective hinj).mul_left (1 / (linkEnergy u - 6))).congr fun i => ?_
  have e4 : 2 * (i + 2) = 2 * i + 4 := by ring
  simp only [Function.comp_apply, e4]
  rw [Core.tail, hK, sixHarmonics_q (by omega), (sixHarmonics_MN (by omega)).1, Comparison.Wj]
  ring

end HarmonicMap
