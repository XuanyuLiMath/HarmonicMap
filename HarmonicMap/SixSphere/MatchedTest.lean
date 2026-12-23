module

public import HarmonicMap.SixSphere.ArrayTrace
public import HarmonicMap.Link.DegreeMass
public import HarmonicMap.Analysis.IntegralCauchySchwarz
public import HarmonicMap.Calculus.LinearHomExt

/-!
# II.1.3: the first matched test

`main.tex` lines 1026–1055. For the first harmonic `A` in a basis with `⟨A e_i, A e_j⟩ = l_i δ_ij`
and a matrix `L` with `L e_i = β_i A e_i`, stability is tested on `P - λ Y_ū - C_L`. The scalars
`λ` and `β_i` stay free. The file also has the forms of `Y_ū` and `C_L` that the second test uses.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d k : ℕ}

/-- A column of `Y_f + C_L` is a variation of `u`. -/
theorem arrayColumn_isLinkVariation {u f : (𝔼 d) → 𝔼 k} (hu : IsSmoothLink d k u)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (L : (𝔼 d) →L[ℝ] 𝔼 k) (b : 𝔼 k) :
    IsLinkVariation u (arrayColumn u f L b) := by
  refine ⟨contDiffOn_homExt_arrayColumn hu.contDiffOn hf L b, fun ξ hξ => ?_⟩
  have h1 := (rotation_isLinkVariation hu hf b).2 ξ hξ
  have h2 := (conformalField_isLinkVariation hu (L.adjoint b)).2 ξ hξ
  rw [arrayColumn, inner_add_right, h2, add_zero]
  exact h1

/-- Stability on the columns of `Y_f + C_L`. -/
theorem reducedTrace_nonneg {u f : (𝔼 d) → 𝔼 k} (hu : IsStableLink d k u)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (L : (𝔼 d) →L[ℝ] 𝔼 k) :
    0 ≤ reducedTrace k (hShift d) u f L := by
  rw [reducedTrace, sub_self, zero_mul, sub_zero]
  exact Finset.sum_nonneg fun α _ =>
    hu.stable _ (arrayColumn_isLinkVariation hu.toIsSmoothLink hf L _)

/-- The forms of `Y_ū` with an array `Y_g + C_M` (`main.tex` lines 1037–1039). -/
theorem reducedBilin_average {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (M : (𝔼 6) →L[ℝ] 𝔼 k) :
    reducedBilin (d := 6) k (hShift 6) u (fun _ => sphereAverage u) 0 u M
        = 6.25 * k * ‖sphereAverage u‖ ^ 2 ∧
      reducedTrace (d := 6) k (hShift 6) u (fun _ => sphereAverage u) 0
        = 6.25 * (‖sphereAverage u‖ ^ 2
          + ((k : ℝ) - 1) * ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) ∧
      reducedBilin (d := 6) k (hShift 6) u (fun _ => sphereAverage u) 0 (fun _ => 0) M = 0 ∧
      ∀ L : (𝔼 6) →L[ℝ] 𝔼 k,
        reducedBilin (d := 6) k (hShift 6) u (fun _ => sphereAverage u) 0 (fun ξ => L ξ) M
          = 6.25 * (((k : ℝ) - 1)
            * ∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6))) := by
  have hs : hShift 6 = 6.25 := by norm_num [hShift]
  have huc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hc : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => sphereAverage u) {0}ᶜ := contDiffOn_const
  have h0 : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => (0 : 𝔼 k)) {0}ᶜ := contDiffOn_const
  have hq : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, sphereAverage u⟫ : ℝ) :=
    huc.inner continuous_const
  have h1 : ∫ ξ, (⟪u ξ, sphereAverage u⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = ‖sphereAverage u‖ ^ 2 := by
    have h := sphereAverage_inner hu.contDiffOn (sphereAverage u)
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm _ _)
  refine ⟨?_, ?_, ?_, fun L => ?_⟩
  · rw [reducedBilin_const hu hharm k _ _ hu.contDiffOn, hs]
    have h2 : ∫ ξ, (⟪sphereAverage u, u ξ⟫
        + ((k : ℝ) - 1) * (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, u ξ⟫)) ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, (k : ℝ) * ⟪u ξ, sphereAverage u⟫ ∂(sphereMeasure (𝔼 6)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
      simp only [real_inner_self_eq_norm_sq, hn, real_inner_comm (sphereAverage u)]
      rw [real_inner_comm]; ring
    rw [h2, integral_const_mul, h1]; ring
  · rw [← reducedBilin_diag, reducedBilin_const hu hharm k _ _ hc, hs]
    have h2 : ∫ ξ, (⟪sphereAverage u, sphereAverage u⟫
        + ((k : ℝ) - 1) * (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, sphereAverage u⟫)) ∂(sphereMeasure (𝔼 6))
        = ‖sphereAverage u‖ ^ 2
          + ((k : ℝ) - 1) * ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
      have i2 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
          ((k : ℝ) - 1) * (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, sphereAverage u⟫) :=
        continuous_const.mul (hq.mul hq)
      rw [integral_add (integrable_const _) (integrable_sphere_of_continuous 6 _ i2),
        integral_const_mul]
      simp [pow_two]
    rw [h2]
  · rw [reducedBilin_const hu hharm k _ _ h0]
    simp
  · rw [reducedBilin_const hu hharm k _ _ (contDiffOn_homExt_clm (d := 6) L), hs]
    have hLc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L ξ :=
      L.continuous.comp continuous_subtype_val
    have h2 : ∫ ξ, (⟪sphereAverage u, L ξ⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = 0 := by
      have h := sphere_inner_mean_zero 6 (L.adjoint (sphereAverage u))
      simp only [ContinuousLinearMap.adjoint_inner_right] at h
      simpa only [real_inner_comm] using h
    have i1 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪sphereAverage u, L ξ⟫ : ℝ) :=
      continuous_const.inner hLc
    have i2 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((k : ℝ) - 1) * (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, L ξ⟫) :=
      continuous_const.mul (hq.mul (huc.inner hLc))
    rw [integral_add (integrable_sphere_of_continuous 6 _ i1)
      (integrable_sphere_of_continuous 6 _ i2), h2, integral_const_mul, zero_add]

/-- The multiplier `e_i ↦ m_i e_i`. -/
theorem sourceDiag_apply_basis (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
    (m : Fin 7 → ℝ) (i : Fin 7) : sourceDiag e m (e i) = m i • e i := by
  simp only [sourceDiag, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, e.inner_eq_ite, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The matrix `L e_i = β_i A e_i`. -/
theorem exists_scaled_firstHarmonic (A : (𝔼 6) →L[ℝ] 𝔼 k)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (β : Fin 7 → ℝ) :
    ∃ L : (𝔼 6) →L[ℝ] 𝔼 k, ∀ i, L (e i) = β i • A (e i) :=
  ⟨A.comp (sourceDiag e β), fun i =>
    (congrArg A (sourceDiag_apply_basis e β i)).trans (map_smul _ _ _)⟩

/-- The forms that contain `C_L` (`main.tex` lines 1032–1034 and 1131). -/
theorem reducedBilin_matched {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (L M : (𝔼 6) →L[ℝ] 𝔼 k)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) :
    reducedBilin (d := 6) k (hShift 6) u (fun _ => 0) L u 0
        = 13.5 / 7 * ∑ i, ⟪firstHarmonic u (e i), L (e i)⟫ ∧
      reducedBilin (d := 6) k (hShift 6) u (fun _ => 0) L (fun ξ => M ξ) 0
        = 9 / 4 * ∫ ξ, currentPairing (d := 6) u (fun ζ => M ζ) L ξ ∂(sphereMeasure (𝔼 6)) ∧
      reducedTrace (d := 6) k (hShift 6) u (fun _ => 0) L
        = 9 / 4 * ∑ i, ∑ j, ⟪L (e i), L (e j)⟫
          * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
  have hs : hShift 6 = 25 / 4 := by norm_num [hShift]
  have h0 : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => (0 : 𝔼 k)) {0}ᶜ := contDiffOn_const
  refine ⟨?_, ?_, ?_⟩
  · rw [reducedBilin_conformal (d := 6) hu hharm k _ hu.contDiffOn L 0 e,
      integral_currentPairing_self (d := 6) hu L e, hs]
    simp only [zero_apply, inner_zero_right, zero_mul, Finset.sum_const_zero]
    push_cast; ring
  · rw [reducedBilin_conformal (d := 6) hu hharm k _ (contDiffOn_homExt_clm (d := 6) M) L 0 e, hs]
    simp only [zero_apply, inner_zero_right, zero_mul, Finset.sum_const_zero]
    push_cast; ring
  · rw [← reducedBilin_diag, reducedBilin_conformal (d := 6) hu hharm k _ h0 L L e,
      integral_currentPairing_const (d := 6) hu hharm 0 L, hs]
    push_cast; ring

/-- **The first test**, `P - λ Y_ū - C_L` with `L e_i = β_i A e_i`; it gives (E.5) after the choice
of `λ` and `β`. Here `l_i = |A e_i|²` and `G_i = ∫ |Z_{e_i}|²`. -/
theorem first_test_nonneg {u : (𝔼 6) → 𝔼 k} (hu : IsStableLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {l : Fin 7 → ℝ}
    (hA : ∀ i j, ⟪firstHarmonic u (e i), firstHarmonic u (e j)⟫ = if i = j then l i else 0)
    (β : Fin 7 → ℝ) (c : ℝ) :
    0 ≤ 6.25 * k - ((k : ℝ) - 2) * linkEnergy u - 2 * c * (6.25 * k * ‖sphereAverage u‖ ^ 2)
      + c ^ 2 * (6.25 * (‖sphereAverage u‖ ^ 2
          + ((k : ℝ) - 1) * ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))))
      - 2 * (13.5 / 7 * ∑ i, β i * l i)
      + 9 / 4 * ∑ i, β i ^ 2 * l i
          * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have hs := hu.toIsSmoothLink
  have hh := hu.harmonic
  obtain ⟨L, hL⟩ := exists_scaled_firstHarmonic (firstHarmonic u) e β
  have hc : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => sphereAverage u) {0}ᶜ := contDiffOn_const
  have h0 : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => (0 : 𝔼 k)) {0}ᶜ := contDiffOn_const
  have h1 : ContDiffOn ℝ ∞ (homExt fun ξ => u ξ + (-c) • sphereAverage u) ({0}ᶜ : Set (𝔼 6)) :=
    hs.contDiffOn.add contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (homExt fun ξ => (u ξ + (-c) • sphereAverage u) + (-1 : ℝ) • (0 : 𝔼 k))
      ({0}ᶜ : Set (𝔼 6)) := h1.add contDiffOn_const
  obtain ⟨f1, -, f3⟩ := reducedBilin_matched hs hh L 0 e
  have h := reducedTrace_nonneg (d := 6) hu h2 (((0 : (𝔼 6) →L[ℝ] 𝔼 k) + (-c) • 0) + (-1 : ℝ) • L)
  rw [reducedTrace_add_smul hs.contDiffOn _ _ _ h1 h0,
    reducedTrace_add_smul hs.contDiffOn _ _ _ hs.contDiffOn hc,
    reducedBilin_add_smul_left hs.contDiffOn _ _ _ hs.contDiffOn hc h0,
    reducedTrace_self hs hh, reducedBilin_comm _ _ _ u (fun _ => sphereAverage u),
    (reducedBilin_average hs hh 0).1, (reducedBilin_average hs hh 0).2.1,
    (reducedBilin_average hs hh L).2.2.1, reducedBilin_comm _ _ _ u (fun _ => 0), f1, f3] at h
  have hs6 : hShift 6 = 6.25 := by norm_num [hShift]
  have g1 : ∑ i, ⟪firstHarmonic u (e i), L (e i)⟫ = ∑ i, β i * l i :=
    Finset.sum_congr rfl fun i _ => by rw [hL, real_inner_smul_right, hA, ite_eq_left rfl]
  have g2 : ∑ i, ∑ j, ⟪L (e i), L (e j)⟫
      * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂(sphereMeasure (𝔼 6))
      = ∑ i, β i ^ 2 * l i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hL, real_inner_smul_left, real_inner_smul_right, hA, ite_eq_left rfl]
      simp only [real_inner_self_eq_norm_sq]; ring
    · intro j _ hj
      rw [hL, hL, real_inner_smul_left, real_inner_smul_right, hA, ite_eq_right (Ne.symm hj)]
      ring
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [g1, g2, hs6] at h
  linarith

/-- `|∫ (u · Lξ) (u · ū)|² ≤ (|ū|² - ∫ (u · ū)²) p_L` (`main.tex` lines 1152–1155). -/
theorem sq_integral_mean_linear_le {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (L : (𝔼 6) →L[ℝ] 𝔼 k) :
    0 ≤ ‖sphereAverage u‖ ^ 2 - ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) ∧
    0 ≤ ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) ∧
    (∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ (‖sphereAverage u‖ ^ 2 - ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        * ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) := by
  have huc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hLc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L ξ :=
    L.continuous.comp continuous_subtype_val
  have hq : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, sphereAverage u⟫ : ℝ) :=
    huc.inner continuous_const
  have hp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, L ξ⟫ : ℝ) := huc.inner hLc
  have hr : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪sphereAverage u, L ξ⟫ : ℝ) :=
    continuous_const.inner hLc
  have h2 : ∫ ξ, (⟪sphereAverage u, L ξ⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = 0 := by
    have h := sphere_inner_mean_zero 6 (L.adjoint (sphereAverage u))
    simp only [ContinuousLinearMap.adjoint_inner_right] at h
    simpa only [real_inner_comm] using h
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, L ξ⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hq.mul hp)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪sphereAverage u, L ξ⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ hr
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, sphereAverage u⟫ ^ 2 : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (hq.pow 2)
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖L ξ‖ ^ 2 - (⟪u ξ, L ξ⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((hLc.norm.pow 2).sub (hp.pow 2))
  have h3 : ∫ ξ, (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, L ξ⟫ - ⟪sphereAverage u, L ξ⟫)
      ∂(sphereMeasure (𝔼 6)) = ∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_sub i1 i2, h2, sub_zero]
  have h4 : ∫ ξ, (‖sphereAverage u‖ ^ 2 - ⟪u ξ, sphereAverage u⟫ ^ 2) ∂(sphereMeasure (𝔼 6))
      = ‖sphereAverage u‖ ^ 2 - ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_sub (integrable_const _) i3]
    simp
  rw [← h3, ← h4]
  -- the Gram inequality for the components perpendicular to the unit vector `u ξ`
  have key : ∀ (x a b : 𝔼 k), ‖x‖ = 1 → 0 ≤ ‖a‖ ^ 2 - ⟪x, a⟫ ^ 2 ∧
      (⟪x, a⟫ * ⟪x, b⟫ - ⟪a, b⟫) ^ 2 ≤ (‖a‖ ^ 2 - ⟪x, a⟫ ^ 2) * (‖b‖ ^ 2 - ⟪x, b⟫ ^ 2) := by
    intro x a b hx
    have e1 : ∀ y z : 𝔼 k, ⟪y - ⟪x, y⟫ • x, z - ⟪x, z⟫ • x⟫ = ⟪y, z⟫ - ⟪x, y⟫ * ⟪x, z⟫ := by
      intro y z
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hx, real_inner_comm x y]
      ring
    have e2 := e1 a a
    have e3 := e1 b b
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e2 e3
    have e4 := real_inner_mul_inner_self_le (a - ⟪x, a⟫ • x) (b - ⟪x, b⟫ • x)
    rw [e1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, e2, e3] at e4
    refine ⟨by nlinarith [sq_nonneg ‖a - ⟪x, a⟫ • x‖], by nlinarith⟩
  have hn : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u ξ‖ = 1 := fun ξ =>
    mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  refine ⟨integral_nonneg fun ξ => (key _ _ 0 (hn ξ)).1,
    integral_nonneg fun ξ => (key _ _ 0 (hn ξ)).1, ?_⟩
  exact sq_integral_le_of_sq_le (i1.sub i2) ((integrable_const _).sub i3) i4
    (fun ξ => (key _ _ 0 (hn ξ)).1) (fun ξ => (key _ _ 0 (hn ξ)).1)
    fun ξ => (key _ _ _ (hn ξ)).2

end HarmonicMap
