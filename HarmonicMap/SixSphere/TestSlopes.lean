module

public import HarmonicMap.SixSphere.TestWedge
public import HarmonicMap.SixSphere.NormalizedFrame

/-!
# Slopes of linear functions in the test array

`main.tex` lines 1504–1535 and 2110–2120. Pairings of `f = V · ū` with `V · u` and with the diagonal
correction are sums over the axes of the slopes `g_i = V e_i · ū`, `D_i` (the first harmonic of
`V · p`) and `Z_i = 7 ∫ ξ_i (V_Z · (u - ū))`; the slopes `Z_i` are bounded by the mass of `p - ū`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `63 ∫ ⟨ξ, m⟩² ⟨ξ, a⟩² = |m|² |a|² + 2 ⟨a, m⟩²` for all vectors. -/
theorem integral_inner_sq_mul_inner_sq (m a : 𝔼 6) :
    ∫ ξ, ⟪(ξ : 𝔼 6), m⟫ ^ 2 * ⟪(ξ : 𝔼 6), a⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (‖m‖ ^ 2 * ‖a‖ ^ 2 + 2 * ⟪a, m⟫ ^ 2) / 63 := by
  rcases eq_or_ne m 0 with rfl | h0
  · simp
  have hm1 : ‖(‖m‖)⁻¹ • m‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have h := sphere_inner_sq_mul_inner_sq (d := 6) hm1 a
  simp only [real_inner_smul_right, mul_pow, mul_assoc] at h
  rw [integral_const_mul] at h
  have hm2 : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h5 : ∀ I : ℝ, ((6 : ℕ) + 1 : ℝ) * (((6 : ℕ) + 3 : ℝ) * ((‖m‖)⁻¹ ^ 2 * I))
      = ‖a‖ ^ 2 + 2 * ((‖m‖)⁻¹ ^ 2 * ⟪a, m⟫ ^ 2) →
      I = (‖m‖ ^ 2 * ‖a‖ ^ 2 + 2 * ⟪a, m⟫ ^ 2) / 63 := fun I hI => by
    push_cast at hI
    field_simp at hI
    linarith
  exact h5 _ h

/-- `∫ (L ξ) g = ∑ (L e_i) ∫ ⟨ξ, e_i⟩ g` for a linear function `L`. -/
theorem integral_linear_mul_eq_sum (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
    (L : (𝔼 6) →L[ℝ] ℝ) {g : sphere (0 : 𝔼 6) 1 → ℝ} (hg : Continuous g) :
    ∫ ξ, L (ξ : 𝔼 6) * g ξ ∂(sphereMeasure (𝔼 6))
      = ∑ i, L (e i) * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * g ξ ∂(sphereMeasure (𝔼 6)) := by
  have h1 : ∀ v : 𝔼 6, L v = ∑ i, L (e i) * ⟪v, e i⟫ := fun v => by
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm, real_inner_comm]
  have hi : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => L (e i) * (⟪(ξ : 𝔼 6), e i⟫ * g ξ))
      (sphereMeasure (𝔼 6)) := fun i => integrable_sphere_of_continuous 6 _
    (continuous_const.mul ((continuous_subtype_val.inner continuous_const).mul hg))
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [h1 (ξ : 𝔼 6), Finset.sum_mul, mul_assoc]

/-- The slope of `V · p` at an axis is `7 ∫ ⟨ξ, a⟩ (V · p)`. -/
theorem firstHarmonic_evenContraction (hu : IsSmoothLink 6 k u) (a : 𝔼 6) :
    firstHarmonic (evenContraction u) a
      = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫
          ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenContraction u ξ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).inner (continuous_evenPart cu)
  have h := firstHarmonic_apply (evenContraction u) hc a
  rw [finrank_euclideanSpace_fin] at h
  rw [h, smul_eq_mul]
  norm_num
  rfl

/-- `∫ f² = ∑ g_i² / 7` for a linear function. -/
theorem integral_linear_sq (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
    (L M : (𝔼 6) →L[ℝ] ℝ) :
    ∫ ξ, L (ξ : 𝔼 6) * M (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = (∑ i, L (e i) * M (e i)) / 7 := by
  rw [integral_linear_mul_eq_sum e L (g := fun ξ => M (ξ : 𝔼 6))
    (M.continuous.comp continuous_subtype_val), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ v : 𝔼 6, M v = ⟪v, (InnerProductSpace.toDual ℝ (𝔼 6)).symm M⟫ := fun v => by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have h2 := sphere_inner_moment 6 (e i) ((InnerProductSpace.toDual ℝ (𝔼 6)).symm M)
  simp only [← h1] at h2
  have h3 : ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * M (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = M (e i) / 7 := by
    rw [h2]; norm_num
  rw [h3, mul_div_assoc]

/-- The pairings of `f = V · ū` in terms of slopes: with `g_i = V e_i · ū`, `D_i` the slope of
`V · p` and `Z_i = 7 ∫ ⟨ξ, e_i⟩ (W ξ · (u - ū))`. -/
theorem slope_pairings (hu : IsSmoothLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (W : (𝔼 6) →L[ℝ] 𝔼 k) :
    (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (∑ i, ⟪normalizedHarmonic u (e i), sphereAverage u⟫ ^ 2) / 7) ∧
    (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
        * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))
      = (∑ i, ⟪normalizedHarmonic u (e i), sphereAverage u⟫
          * firstHarmonic (evenContraction u) (e i)) / 7) ∧
    (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ * ⟪u ξ - sphereAverage u, W (ξ : 𝔼 6)⟫
        ∂(sphereMeasure (𝔼 6))
      = (∑ i, ⟪normalizedHarmonic u (e i), sphereAverage u⟫
          * (7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪W (ξ : 𝔼 6), u ξ - sphereAverage u⟫
            ∂(sphereMeasure (𝔼 6)))) / 7) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cz := continuous_oddPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have cW : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => W ξ := W.continuous.comp continuous_subtype_val
  let L : (𝔼 6) →L[ℝ] ℝ := (innerSL ℝ (sphereAverage u)).comp (normalizedHarmonic u)
  have hL : ∀ v, ⟪normalizedHarmonic u v, sphereAverage u⟫ = L v := fun v => real_inner_comm _ _
  simp only [hL]
  refine ⟨?_, ?_, ?_⟩
  · have h := integral_linear_sq e L L
    simpa only [pow_two] using h
  · -- parity: only the even part of `u` contributes
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        L ξ * (⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _
        ((L.continuous.comp continuous_subtype_val).mul (cV.inner cp))
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        L ξ * (⟪normalizedHarmonic u (ξ : 𝔼 6), oddPart u ξ⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _
        ((L.continuous.comp continuous_subtype_val).mul (cV.inner cz))
    have h0 : ∫ ξ, L (ξ : 𝔼 6) * ⟪normalizedHarmonic u (ξ : 𝔼 6), oddPart u ξ⟫
        ∂(sphereMeasure (𝔼 6)) = 0 :=
      sphere_integral_eq_zero_of_odd (d := 6)
        (f := fun ξ => L ξ * (⟪normalizedHarmonic u ξ, oddPart u ξ⟫ : ℝ)) fun ξ => by
        rw [oddPart_neg, map_neg, map_neg, inner_neg_left, inner_neg_right]
        ring
    have h1 : (fun ξ : sphere (0 : 𝔼 6) 1 => L ξ * (⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ : ℝ))
        = fun ξ : sphere (0 : 𝔼 6) 1 => L ξ * ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫
          + L ξ * ⟪normalizedHarmonic u (ξ : 𝔼 6), oddPart u ξ⟫ := by
      funext ξ
      rw [← mul_add, ← inner_add_right, evenPart_add_oddPart, real_inner_comm]
    rw [h1, integral_add i1 i2, h0, add_zero,
      integral_linear_mul_eq_sum e L (g := fun ξ => ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫)
        (cV.inner cp), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [firstHarmonic_evenContraction hu]
    ring
  · have h1 := integral_linear_mul_eq_sum e L
      (g := fun ξ => ⟪W (ξ : 𝔼 6), u ξ - sphereAverage u⟫) (cW.inner (cu.sub continuous_const))
    simp only [real_inner_comm (W _)] at h1 ⊢
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The first harmonic of `V · p` has mass `∑ D_i² / 7`, at most the mass of `V · p`. -/
theorem firstHarmonicMass_evenContraction (hu : IsSmoothLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) :
    firstHarmonicMass (evenContraction u) = (∑ i, firstHarmonic (evenContraction u) (e i) ^ 2) / 7 ∧
      firstHarmonicMass (evenContraction u) ≤ evenContractionMass u := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenContraction u ξ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).inner (continuous_evenPart cu)
  have h1 : firstHarmonicMass (evenContraction u)
      = (∑ i, firstHarmonic (evenContraction u) (e i) ^ 2) / 7 := by
    have h := integral_linear_sq e (firstHarmonic (evenContraction u))
      (firstHarmonic (evenContraction u))
    simp only [← pow_two] at h
    rw [← h, firstHarmonicMass]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨h1, ?_⟩
  -- Bessel's inequality in degree one
  have h2 := sphere_bessel_one (d := 6) hc
  obtain ⟨y, hy⟩ : ∃ y, y = ∫ ξ, evenContraction u ξ • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  rw [← hy] at h2
  have h3 : ∀ a, firstHarmonic (evenContraction u) a = 7 * ⟪a, y⟫ := fun a => by
    have hi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => evenContraction u ξ • (ξ : 𝔼 6))
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (hc.smul continuous_subtype_val)
    rw [firstHarmonic_evenContraction hu, hy, ← integral_inner hi]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right, real_inner_comm a, evenContraction]
    ring
  have h4 : ∑ i, firstHarmonic (evenContraction u) (e i) ^ 2 = 49 * ‖y‖ ^ 2 := by
    simp only [h3, mul_pow, ← Finset.mul_sum, e.sum_sq_inner_right]
    norm_num
  rw [h1, h4]
  have h5 : evenContractionMass u = ∫ ξ, evenContraction u ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := rfl
  rw [h5]
  push_cast at h2
  linarith

/-- The slopes of a linear correction are bounded by the mass of `p - ū`:
`∑ Z_i² / 7 ≤ (4/21) (∑ |W e_i|²) ∫ |p - ū|²` (`main.tex` lines 2110–2120, with
`4/21` for `2/9`). -/
theorem sum_correction_slopes_le (hu : IsSmoothLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (W : (𝔼 6) →L[ℝ] 𝔼 k) :
    (∑ i, (7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪W (ξ : 𝔼 6), u ξ - sphereAverage u⟫
        ∂(sphereMeasure (𝔼 6))) ^ 2) / 7
      ≤ 4 / 21 * (∑ i, ‖W (e i)‖ ^ 2)
        * ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cz := continuous_oddPart cu
  have cW : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => W ξ := W.continuous.comp continuous_subtype_val
  have cl : ∀ v : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), v⟫ : ℝ) :=
    fun v => continuous_subtype_val.inner continuous_const
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 7 → ℝ, Z = fun i => 7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫
      * ⟪W (ξ : 𝔼 6), u ξ - sphereAverage u⟫ ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : 𝔼 6, y = ∑ i, Z i • e i := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    ⟨_, rfl⟩
  have hZe : ∀ i, (7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪W (ξ : 𝔼 6), u ξ - sphereAverage u⟫
      ∂(sphereMeasure (𝔼 6))) = Z i := fun i => by rw [hZ]
  simp only [hZe]
  rw [← hq]
  have hq0 : 0 ≤ q := hq ▸ integral_nonneg fun ξ => sq_nonneg _
  have hye : ∀ i, ⟪e i, y⟫ = Z i := fun i => by
    rw [hy, inner_sum]
    simp only [real_inner_smul_right, e.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hyn : ∑ i, Z i ^ 2 = ‖y‖ ^ 2 := by
    rw [← e.sum_sq_inner_right y]
    simp only [hye]
  rw [hyn]
  obtain ⟨Tp, hTp⟩ : ∃ Tp, Tp = ∑ i, ‖W (e i)‖ ^ 2 := ⟨_, rfl⟩
  rw [← hTp]
  have hTp0 : 0 ≤ Tp := hTp ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  -- the second moments of `W`, in a basis of the target
  let ε := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
  have hw1 : ∀ v : 𝔼 6, ‖W v‖ ^ 2 = ∑ α, ⟪v, W.adjoint (ε α)⟫ ^ 2 := fun v => by
    simp only [ContinuousLinearMap.adjoint_inner_right]
    exact (ε.sum_sq_inner_left (W v)).symm
  have hw2 : ∑ α, ‖W.adjoint (ε α)‖ ^ 2 = Tp := by
    simp only [← e.sum_sq_inner_right (W.adjoint _), ContinuousLinearMap.adjoint_inner_right]
    rw [Finset.sum_comm, hTp]
    exact Finset.sum_congr rfl fun i _ => ε.sum_sq_inner_left (W (e i))
  have hWy : ‖W y‖ ^ 2 ≤ Tp * ‖y‖ ^ 2 := by
    rw [hw1, ← hw2, Finset.sum_mul]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [← mul_pow, mul_comm]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  have hm4 : ∫ ξ, ⟪(ξ : 𝔼 6), y⟫ ^ 2 * ‖W (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (‖y‖ ^ 2 * Tp + 2 * ‖W y‖ ^ 2) / 63 := by
    have hi : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), y⟫ : ℝ) ^ 2 * ⟪(ξ : 𝔼 6), W.adjoint (ε α)⟫ ^ 2) (sphereMeasure (𝔼 6)) :=
      fun α => integrable_sphere_of_continuous 6 _ (((cl y).pow 2).mul ((cl _).pow 2))
    simp only [hw1 (Subtype.val _), Finset.mul_sum]
    rw [integral_finsetSum _ fun α _ => hi α]
    simp only [integral_inner_sq_mul_inner_sq]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw2, hw1 y]
    simp only [real_inner_comm y]
  have hm2 : ∫ ξ, ⟪(ξ : 𝔼 6), y⟫ * ⟪W (ξ : 𝔼 6), W y⟫ ∂(sphereMeasure (𝔼 6)) = ‖W y‖ ^ 2 / 7 := by
    have h := sphere_inner_moment 6 y (W.adjoint (W y))
    simp only [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at h
    rw [h]; norm_num
  -- `Φ = ⟨ξ, y⟩ W ξ - W y / 7`
  let Φ : sphere (0 : 𝔼 6) 1 → 𝔼 k := fun ξ => (⟪(ξ : 𝔼 6), y⟫ : ℝ) • W ξ - (1 / 7 : ℝ) • W y
  have cΦ : Continuous Φ := ((cl y).smul cW).sub continuous_const
  have hΦ : ∫ ξ, ‖Φ ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 4 / 147 * Tp * ‖y‖ ^ 2 := by
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), y⟫ : ℝ) ^ 2 * ‖W ξ‖ ^ 2)
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (((cl y).pow 2).mul (cW.norm.pow 2))
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 / 7 * ((⟪(ξ : 𝔼 6), y⟫ : ℝ) * ⟪W ξ, W y⟫)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _
        (continuous_const.mul ((cl y).mul (cW.inner continuous_const)))
    have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), y⟫ : ℝ) ^ 2 * ‖W ξ‖ ^ 2
        - 2 / 7 * ((⟪(ξ : 𝔼 6), y⟫ : ℝ) * ⟪W ξ, W y⟫)) (sphereMeasure (𝔼 6)) := i1.sub i2
    have h : (fun ξ : sphere (0 : 𝔼 6) 1 => ‖Φ ξ‖ ^ 2)
        = fun ξ : sphere (0 : 𝔼 6) 1 => ((⟪(ξ : 𝔼 6), y⟫ : ℝ) ^ 2 * ‖W ξ‖ ^ 2
          - 2 / 7 * (⟪(ξ : 𝔼 6), y⟫ * ⟪W ξ, W y⟫)) + ‖W y‖ ^ 2 / 49 := by
      funext ξ
      simp only [Φ]
      rw [@norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
      norm_num
      ring
    rw [h, integral_add i12 (integrable_const _), integral_sub i1 i2, integral_const_mul, hm4, hm2]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  -- `|y|² = 7 ∫ Φ · (p - ū)`
  have hmain : ‖y‖ ^ 2 = 7 * ∫ ξ, ⟪Φ ξ, evenPart u ξ - sphereAverage u⟫ ∂(sphereMeasure (𝔼 6)) := by
    have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪W ξ, u ξ - sphereAverage u⟫ : ℝ) :=
      cW.inner (cu.sub continuous_const)
    have h1 := integral_linear_mul_eq_sum e (innerSL ℝ y)
      (g := fun ξ => ⟪W (ξ : 𝔼 6), u ξ - sphereAverage u⟫) cg
    simp only [innerSL_apply_apply, real_inner_comm _ y] at h1
    have h2 : ‖y‖ ^ 2 = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), y⟫ * ⟪W (ξ : 𝔼 6), u ξ - sphereAverage u⟫
        ∂(sphereMeasure (𝔼 6)) := by
      rw [h1, ← hyn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hye i, pow_two]
      nth_rewrite 2 [← hZe i]
      ring
    rw [h2]
    congr 1
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪Φ ξ, evenPart u ξ - sphereAverage u⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cΦ.inner (cp.sub continuous_const))
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((⟪(ξ : 𝔼 6), y⟫ : ℝ) * ⟪W ξ, oddPart u ξ⟫ - 1 / 7 * ⟪W y, oddPart u ξ⟫))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
      (((cl y).mul (cW.inner cz)).sub (continuous_const.mul (continuous_const.inner cz)))
    have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (1 / 7 * (⟪W y, u ξ⟫ - ⟪W y, sphereAverage u⟫) : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _
        (continuous_const.mul ((continuous_const.inner cu).sub continuous_const))
    have h3 : ∫ ξ, (⟪(ξ : 𝔼 6), y⟫ * ⟪W (ξ : 𝔼 6), oddPart u ξ⟫ - 1 / 7 * ⟪W y, oddPart u ξ⟫)
        ∂(sphereMeasure (𝔼 6)) = 0 :=
      sphere_integral_eq_zero_of_odd (d := 6)
        (f := fun ξ => (⟪ξ, y⟫ : ℝ) * ⟪W ξ, oddPart u ξ⟫ - 1 / 7 * ⟪W y, oddPart u ξ⟫) fun ξ => by
        simp only [oddPart_neg, map_neg, inner_neg_left, inner_neg_right]
        ring
    have h4 : ∫ ξ, (1 / 7 * (⟪W y, u ξ⟫ - ⟪W y, sphereAverage u⟫) : ℝ) ∂(sphereMeasure (𝔼 6))
        = 0 := by
      have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪W y, u ξ⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
        integrable_sphere_of_continuous 6 _ (continuous_const.inner cu)
      rw [integral_const_mul, integral_sub i4 (integrable_const _),
        integral_inner (integrable_sphere_of_continuous 6 _ cu)]
      simp only [integral_const, probReal_univ, one_smul]
      rw [sphereAverage, sub_self, mul_zero]
    have h5 : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), y⟫ : ℝ) * ⟪W ξ, u ξ - sphereAverage u⟫)
        = fun ξ : sphere (0 : 𝔼 6) 1 => (⟪Φ ξ, evenPart u ξ - sphereAverage u⟫
          + (⟪(ξ : 𝔼 6), y⟫ * ⟪W ξ, oddPart u ξ⟫ - 1 / 7 * ⟪W y, oddPart u ξ⟫))
          + 1 / 7 * (⟪W y, u ξ⟫ - ⟪W y, sphereAverage u⟫) := by
      funext ξ
      have h6 : u ξ = evenPart u ξ + oddPart u ξ := (evenPart_add_oddPart _).symm
      simp only [Φ, inner_sub_left, inner_sub_right, real_inner_smul_left]
      rw [h6]
      simp only [inner_add_right]
      ring
    have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪Φ ξ, evenPart u ξ - sphereAverage u⟫ : ℝ)
          + (⟪(ξ : 𝔼 6), y⟫ * ⟪W ξ, oddPart u ξ⟫ - 1 / 7 * ⟪W y, oddPart u ξ⟫))
        (sphereMeasure (𝔼 6)) := i1.add i2
    rw [h5, integral_add i12 i3, h4, add_zero, integral_add i1 i2, h3, add_zero]
  have hCS := sq_integral_le_of_sq_le (μ := sphereMeasure (𝔼 6))
    (h := fun ξ => ⟪Φ ξ, evenPart u ξ - sphereAverage u⟫) (f := fun ξ => ‖Φ ξ‖ ^ 2)
    (g := fun ξ => ‖evenPart u ξ - sphereAverage u‖ ^ 2)
    (integrable_sphere_of_continuous 6 _ (cΦ.inner (cp.sub continuous_const)))
    (integrable_sphere_of_continuous 6 _ (cΦ.norm.pow 2))
    (integrable_sphere_of_continuous 6 _ ((cp.sub continuous_const).norm.pow 2))
    (fun ξ => sq_nonneg _) (fun ξ => sq_nonneg _) fun ξ => by
      rw [← mul_pow]
      exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  rw [← hq] at hCS
  have h7 : (‖y‖ ^ 2) ^ 2 ≤ ‖y‖ ^ 2 * (4 / 3 * Tp * q) := by
    have h8 := mul_le_mul_of_nonneg_right hΦ hq0
    nth_rewrite 1 [hmain]
    rw [mul_pow]
    linarith
  have h9 : ‖y‖ ^ 2 ≤ 4 / 3 * Tp * q := by
    rcases eq_or_lt_of_le (sq_nonneg ‖y‖) with h0 | h0
    · rw [← h0]; positivity
    · rw [pow_two (‖y‖ ^ 2)] at h7
      exact le_of_mul_le_mul_left h7 h0
  linarith

end HarmonicMap
