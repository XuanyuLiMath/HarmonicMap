module

public import HarmonicMap.SixSphere.TestPairing
public import HarmonicMap.SixSphere.TestCross
public import HarmonicMap.SixSphere.NormalizedFrame
public import HarmonicMap.Link.Stress

/-!
# The reduced trace of the linear part of a test

`main.tex` lines 1408–1431 and 2040–2075. The reduced trace of the array of `a V + V_Z` with the
matrix `b V + k_Z V_Z` is computed in a singular frame; the terms linear in the correction cancel.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The pairing of the current of `u` with a sum of linear maps. -/
theorem integral_currentPairing_add (hu : IsSmoothLink 6 k u) (L L' M M' : (𝔼 6) →L[ℝ] 𝔼 k)
    (a b : ℝ) :
    ∫ ξ, currentPairing (d := 6) u (fun ζ => (a • L + L') ζ) (b • M + M') ξ ∂(sphereMeasure (𝔼 6))
      = a * b * (∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) M ξ ∂(sphereMeasure (𝔼 6)))
        + a * (∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) M' ξ ∂(sphereMeasure (𝔼 6)))
        + b * (∫ ξ, currentPairing (d := 6) u (fun ζ => L' ζ) M ξ ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, currentPairing (d := 6) u (fun ζ => L' ζ) M' ξ ∂(sphereMeasure (𝔼 6)) := by
  have hi : ∀ A B : (𝔼 6) →L[ℝ] 𝔼 k, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      currentPairing (d := 6) u (fun ζ => A ζ) B ξ) (sphereMeasure (𝔼 6)) := fun A B =>
    integrable_currentPairing hu.contDiffOn (contDiffOn_homExt_clm A) B
  have h : (fun ξ : sphere (0 : 𝔼 6) 1 =>
      currentPairing (d := 6) u (fun ζ => (a • L + L') ζ) (b • M + M') ξ)
      = fun ξ : sphere (0 : 𝔼 6) 1 => ((a * b * currentPairing (d := 6) u (fun ζ => L ζ) M ξ
        + a * currentPairing (d := 6) u (fun ζ => L ζ) M' ξ)
        + b * currentPairing (d := 6) u (fun ζ => L' ζ) M ξ)
        + currentPairing (d := 6) u (fun ζ => L' ζ) M' ξ := by
    funext ξ
    simp only [currentPairing, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_apply, smul_apply, inner_add_right, real_inner_smul_right]
    ring
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      a * b * currentPairing (d := 6) u (fun ζ => L ζ) M ξ
        + a * currentPairing (d := 6) u (fun ζ => L ζ) M' ξ) (sphereMeasure (𝔼 6)) :=
    ((hi L M).const_mul _).add ((hi L M').const_mul _)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (a * b * currentPairing (d := 6) u (fun ζ => L ζ) M ξ
        + a * currentPairing (d := 6) u (fun ζ => L ζ) M' ξ)
        + b * currentPairing (d := 6) u (fun ζ => L' ζ) M ξ) (sphereMeasure (𝔼 6)) :=
    i1.add ((hi L' M).const_mul _)
  rw [h, integral_add i2 (hi L' M'), integral_add i1 ((hi L' M).const_mul _),
    integral_add ((hi L M).const_mul _) ((hi L M').const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- `∫ ⟨u ∧ du, V ∧ dV⟩ = 6 - L_A / s`. -/
theorem integral_currentPairing_normalized (hu : IsSmoothLink 6 k u)
    (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, currentPairing (d := 6) u (fun ζ => normalizedHarmonic u ζ) (normalizedHarmonic u) ξ
        ∂(sphereMeasure (𝔼 6)) = 6 - currentLoss u / firstHarmonicMass u := by
  have h1 : currentLoss u = 6 * firstHarmonicMass u
      - ∫ ξ, currentPairing (d := 6) u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) ξ
          ∂(sphereMeasure (𝔼 6)) := by
    rw [currentLoss]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have h := wedgePairing_clm hu.contDiffOn (fun ζ => firstHarmonic u ζ) (firstHarmonic u) ξ.2
    simp only [inner_bivector]
    exact h
  have h2 : ∀ ξ : 𝔼 6, currentPairing (d := 6) u (fun ζ => normalizedHarmonic u ζ)
      (normalizedHarmonic u) ξ = (firstHarmonicMass u)⁻¹
        * currentPairing (d := 6) u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) ξ := fun ξ => by
    have h3 : (√(firstHarmonicMass u))⁻¹ * (√(firstHarmonicMass u))⁻¹
        = (firstHarmonicMass u)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hs.le]
    simp only [currentPairing, Finset.mul_sum, ← h3, normalizedHarmonic, smul_apply,
      real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [h2]
  rw [integral_const_mul, h1]
  field_simp
  ring

/-- `∫ |Vᵗ u|² = 1 + U_A / s`. -/
theorem integral_normSq_normalized_adjoint (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ‖(normalizedHarmonic u).adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = 1 + transposeExcess u / firstHarmonicMass u := by
  have h2 : ∀ w : 𝔼 k, ‖(normalizedHarmonic u).adjoint w‖ ^ 2
      = (firstHarmonicMass u)⁻¹ * ‖(firstHarmonic u).adjoint w‖ ^ 2 := fun w => by
    have h3 : (normalizedHarmonic u).adjoint w
        = (√(firstHarmonicMass u))⁻¹ • (firstHarmonic u).adjoint w := by
      refine ext_inner_left ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, normalizedHarmonic, smul_apply,
        real_inner_smul_left]
    rw [h3, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hs.le]
  simp only [h2]
  rw [integral_const_mul, transposeExcess]
  field_simp
  ring

/-- In a singular frame `|V v|² = ∑ x_i ⟨e_i, v⟩²`. -/
theorem normSq_normalizedHarmonic_eq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (v : 𝔼 6) : ‖normalizedHarmonic u v‖ ^ 2 = ∑ i, x i * ⟪e i, v⟫ ^ 2 := by
  obtain ⟨h1, -, -⟩ := normalized_frame hF hs
  conv_lhs => rw [← e.sum_repr' v]
  rw [map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right, h1, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The energies of the conformal fields at the axes: `∑ G_i = E` and
`∑ x_i G_i = E + 2.5 t k_e`. -/
theorem sum_conformal_energy (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    ∑ i, ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = linkEnergy u ∧
      ∑ i, x i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
        = linkEnergy u + 2.5 * ((linkEnergy u - 6) * (sixHarmonics u x).kE) := by
  obtain ⟨-, -, hsum⟩ := normalized_frame hF hs
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cl : ∀ i, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) := fun i =>
    continuous_subtype_val.inner continuous_const
  have hst : ∀ i, 2 * (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      + 5 * (∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = linkEnergy u := fun i => by
    have h := conformalField_stress (d := 6) hu hharm (e i)
    have h1 : ‖e i‖ = 1 := e.norm_eq_one i
    rw [h1, one_pow, one_mul] at h
    norm_num at h
    exact h
  have hi : ∀ (c : ℝ) i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      c * (gradNormSq (homExt u) ξ * (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2)) (sphereMeasure (𝔼 6)) :=
    fun c i => integrable_sphere_of_continuous 6 _
      (continuous_const.mul (ce.mul ((cl i).pow 2)))
  have key : ∀ c : Fin 7 → ℝ,
      ∑ i, c i * (∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, gradNormSq (homExt u) ξ * ∑ i, c i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)) := fun c => by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => hi (c i) i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · have h1 := key fun _ => 1
    simp only [one_mul] at h1
    have h2 : ∫ ξ, gradNormSq (homExt u) ξ * ∑ i, ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
        = linkEnergy u := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [e.sum_sq_inner_left, mem_sphere_zero_iff_norm.mp ξ.2, one_pow, mul_one]
    rw [h2] at h1
    have h3 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hst i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1] at h3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  · have h1 := key x
    have h2 : ∫ ξ, gradNormSq (homExt u) ξ * ∑ i, x i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
        ∂(sphereMeasure (𝔼 6)) = linkEnergy u - (linkEnergy u - 6) * (sixHarmonics u x).kE := by
      have h3 : (linkEnergy u - 6) * (sixHarmonics u x).kE
          = ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)) :=
        mul_div_cancel₀ _ (by linarith)
      have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
        (normalizedHarmonic u).continuous.comp continuous_subtype_val
      have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ)
          (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ce
      have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          gradNormSq (homExt u) ξ * lengthDefect u ξ) (sphereMeasure (𝔼 6)) :=
        integrable_sphere_of_continuous 6 _ (ce.mul (continuous_const.sub (cV.norm.pow 2)))
      rw [h3]
      change _ = (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6))) - _
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [lengthDefect, normSq_normalizedHarmonic_eq hF hs, real_inner_comm _ (ξ : 𝔼 6)]
      ring
    rw [h2] at h1
    have h3 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => congrArg (x i * ·) (hst i)
    simp only [mul_add] at h3
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum] at h3
    have h4 : ∀ (c : ℝ) (g : Fin 7 → ℝ), ∑ i, x i * (c * g i) = c * ∑ i, x i * g i := fun c g => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4 2, h4 5, h1] at h3
    linarith

/-- If `η = 0` in `x_i p_i = η (1 - x_i)`, then the correction vanishes. -/
theorem corrMap_eq_zero_of_diag (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    {T : TestCoeffs} (hp : ∀ i, x i * T.p i = 0) : corrMap u e T = 0 := by
  obtain ⟨h1, -, -⟩ := normalized_frame hF hs
  have h2 : ∀ i, corrMap u e T (e i) = 0 := fun i => by
    rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul,
      ← norm_eq_zero, ← sq_eq_zero_iff (a := ‖_‖), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← real_inner_self_eq_norm_sq, h1, ite_eq_left rfl]
    linear_combination T.p i * hp i
  ext1 v
  rw [← e.sum_repr' v, map_sum, map_sum]
  simp only [map_smul, h2, zero_apply]

/-- The matrix `(b A + k_Z Z) / √s = b V + k_Z V_Z`. -/
theorem testMatrix_eq_add (u : (𝔼 6) → 𝔼 k)
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (T : TestCoeffs) :
    testMatrix u e T = T.b • normalizedHarmonic u + T.kZ • corrMap u e T := by
  ext1 v
  have h : sourceDiag e (fun i => T.b + T.kZ * T.p i) v = T.b • v + T.kZ • sourceDiag e T.p v := by
    rw [← sourceDiag_const e T.b v]
    simp only [sourceDiag, sum_apply, smul_apply, Finset.smul_sum, ← Finset.sum_add_distrib,
      smul_smul, ← add_smul]
  simp only [testMatrix, corrMap, ContinuousLinearMap.comp_apply, h, map_add, map_smul, add_apply,
    smul_apply]

/-- The pairing of the current with a multiple of a linear map. -/
theorem integral_currentPairing_smul (u : (𝔼 6) → 𝔼 k) (L M : (𝔼 6) →L[ℝ] 𝔼 k) (c : ℝ) :
    ∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) (c • M) ξ ∂(sphereMeasure (𝔼 6))
      = c * ∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) M ξ ∂(sphereMeasure (𝔼 6)) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [currentPairing, Finset.mul_sum, smul_apply, real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The pairings of `u` with the images of the axes: `∫ |Lᵗ u|² = ∑ m_i² ∫ (u · V e_i)²` for
`L e_i = m_i V e_i`. -/
theorem integral_normSq_diag_adjoint (hu : IsSmoothLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (L : (𝔼 6) →L[ℝ] 𝔼 k)
    {m : Fin 7 → ℝ} (hL : ∀ i, L (e i) = m i • normalizedHarmonic u (e i)) :
    ∫ ξ, ‖L.adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ∑ i, m i ^ 2 * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => integrable_sphere_of_continuous 6
    (fun ξ => m i ^ 2 * (⟪u ξ, normalizedHarmonic u (e i)⟫ : ℝ) ^ 2)
    (continuous_const.mul ((cu.inner continuous_const).pow 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [← e.sum_sq_inner_right (L.adjoint _), ContinuousLinearMap.adjoint_inner_right, hL,
    real_inner_comm (u _), real_inner_smul_right, mul_pow]

/-- The reduced trace of the linear part of a test (`main.tex` lines 2040–2075). -/
theorem linear_trace_eq (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (T : TestCoeffs) {η : ℝ}
    (hdiag : ∀ i, x i * T.p i = η * (1 - x i))
    (hmix : η * (4.5 * (T.a * T.kZ + T.b) - 2 * T.a * (T.r - 1)) = 0) :
    reducedTrace (d := 6) T.r (hShift 6) u (fun ζ => rotMap u e T ζ) (testMatrix u e T)
      = T.a ^ 2 * (12.25 + 0.25 * (T.r - 1))
        + T.a ^ 2 * (T.r - 1) * (transposeExcess u + currentLoss u - 5.25 * wedgeMass u)
            / firstHarmonicMass u
        + 4.5 * T.a * T.b * (6 - currentLoss u / firstHarmonicMass u)
        + 2.25 * T.b ^ 2 * ((linkEnergy u - 6) + 6
            + 2.5 * ((linkEnergy u - 6) * (sixHarmonics u x).kE))
        + diagSquare u e x T
        + 2 * T.a * (T.r - 1) * (∑ i, T.p i * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)))
        - 5 * T.ρ * η * ((linkEnergy u - 6) * (sixHarmonics u x).kE)
        - 5.25 * (T.r - 1) * ((∫ ξ, (‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2
            - ⟪u ξ, rotMap u e T (ξ : 𝔼 6)⟫ ^ 2) ∂(sphereMeasure (𝔼 6)))
          - T.a ^ 2 * wedgeMass u / firstHarmonicMass u) := by
  obtain ⟨hV, -, hsum⟩ := normalized_frame hF hs
  obtain ⟨hG1, hG2⟩ := sum_conformal_energy hu hharm hF hs ht
  have hrot : rotMap u e T = T.a • normalizedHarmonic u + corrMap u e T := by
    ext1 v
    rw [rotMap_eq_add, add_apply, smul_apply]
  have hrote : ∀ i, rotMap u e T (e i) = (T.a + T.p i) • normalizedHarmonic u (e i) := fun i => by
    rw [rotMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul]
  have hmate : ∀ i, testMatrix u e T (e i)
      = (T.b + T.kZ * T.p i) • normalizedHarmonic u (e i) := fun i => by
    rw [testMatrix, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul]
  have hxp : ∑ i, x i * T.p i = 0 := by
    simp only [hdiag, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
    norm_num
  -- the squares of the columns
  have t1 : ∑ i, ‖rotMap u e T (e i)‖ ^ 2 = 7 * T.a ^ 2 + T.correction x := by
    have h : ∀ i, ‖rotMap u e T (e i)‖ ^ 2
        = T.a ^ 2 * x i + 2 * T.a * (x i * T.p i) + x i * T.p i ^ 2 := fun i => by
      rw [hrote, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq, hV,
        ite_eq_left rfl]
      ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hxp, TestCoeffs.correction]
    ring
  -- the transposed map
  have t2 : ∫ ξ, ‖(rotMap u e T).adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = T.a ^ 2 * (1 + transposeExcess u / firstHarmonicMass u)
        + 2 * T.a * (∑ i, T.p i * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)))
        + ∑ i, T.p i ^ 2 * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have h1 := integral_normSq_diag_adjoint hu e (normalizedHarmonic u) (m := fun _ => 1)
      fun i => (one_smul ℝ _).symm
    rw [integral_normSq_normalized_adjoint hs] at h1
    simp only [one_pow, one_mul] at h1
    rw [integral_normSq_diag_adjoint hu e (rotMap u e T) hrote, h1]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the currents
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = ∫ ξ, currentPairing (d := 6) u (fun ζ => normalizedHarmonic u ζ)
      (corrMap u e T) ξ ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = ∫ ξ, currentPairing (d := 6) u (fun ζ => corrMap u e T ζ)
      (corrMap u e T) ξ ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  have hcomm : ∫ ξ, currentPairing (d := 6) u (fun ζ => corrMap u e T ζ) (normalizedHarmonic u) ξ
      ∂(sphereMeasure (𝔼 6)) = c₁ := by
    rw [hc₁]
    exact integral_currentPairing_comm hu hharm (normalizedHarmonic u) (corrMap u e T)
  have t3 : ∫ ξ, currentPairing (d := 6) u (fun ζ => rotMap u e T ζ) (rotMap u e T) ξ
      ∂(sphereMeasure (𝔼 6))
      = T.a ^ 2 * (6 - currentLoss u / firstHarmonicMass u) + 2 * T.a * c₁ + c₂ := by
    rw [hrot, integral_currentPairing_add hu, hcomm, integral_currentPairing_normalized hu hs,
      ← hc₁, ← hc₂]
    ring
  have t4 : ∫ ξ, currentPairing (d := 6) u (fun ζ => rotMap u e T ζ) (testMatrix u e T) ξ
      ∂(sphereMeasure (𝔼 6)) = T.a * T.b * (6 - currentLoss u / firstHarmonicMass u)
        + (T.a * T.kZ + T.b) * c₁ + T.kZ * c₂ := by
    rw [hrot, testMatrix_eq_add, integral_currentPairing_add hu, hcomm,
      integral_currentPairing_normalized hu hs, integral_currentPairing_smul,
      integral_currentPairing_smul, ← hc₁, ← hc₂]
    ring
  have hmix' : c₁ * (4.5 * (T.a * T.kZ + T.b) - 2 * T.a * (T.r - 1)) = 0 := by
    rcases mul_eq_zero.mp hmix with h | h
    · have h0 : corrMap u e T = 0 := corrMap_eq_zero_of_diag hF hs fun i => by
        rw [hdiag, h, zero_mul]
      rw [hc₁, h0]
      simp [currentPairing]
    · rw [h, mul_zero]
  -- the conformal fields
  have t5 : ∑ i, ∑ j, ⟪testMatrix u e T (e i), testMatrix u e T (e j)⟫
      * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂(sphereMeasure (𝔼 6))
      = T.b ^ 2 * (linkEnergy u + 2.5 * ((linkEnergy u - 6) * (sixHarmonics u x).kE))
        - 5 * T.b * T.kZ * η * ((linkEnergy u - 6) * (sixHarmonics u x).kE)
        + T.kZ ^ 2 * ∑ i, x i * T.p i ^ 2
          * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have h : ∀ i, ∑ j, ⟪testMatrix u e T (e i), testMatrix u e T (e j)⟫
        * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂(sphereMeasure (𝔼 6))
        = (T.b ^ 2 + -(2 * T.b * T.kZ * η))
            * (x i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + 2 * T.b * T.kZ * η * (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + T.kZ ^ 2 * (x i * T.p i ^ 2
            * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := fun i => by
      simp only [hmate, real_inner_smul_left, real_inner_smul_right, hV, mul_ite, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, real_inner_self_eq_norm_sq]
      linear_combination (2 * T.b * T.kZ
        * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) * hdiag i
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hG1, hG2]
    ring
  rw [reducedTrace_clm_pair hu hharm T.r (rotMap u e T) (testMatrix u e T) e, t1, t2, t3, t4, t5,
    diagSquare, ← hc₂, TestCoeffs.ρ]
  generalize (∫ ξ, (‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2
    - ⟪u ξ, rotMap u e T (ξ : 𝔼 6)⟫ ^ 2) ∂(sphereMeasure (𝔼 6))) = Wr
  generalize (∑ i, T.p i * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) = S₁
  generalize (∑ i, T.p i ^ 2 * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2
    ∂(sphereMeasure (𝔼 6))) = S₂
  generalize (∑ i, x i * T.p i ^ 2
    * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = S₃
  linear_combination hmix'

end HarmonicMap
