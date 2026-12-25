module

public import HarmonicMap.SixSphere.TestLinear

/-!
# The residual of the first harmonic in the test

`main.tex` lines 1472–1500 and 2045–2054. The part `u - A ξ` is perpendicular to the linear
functions and has mass `1 - s`. This gives the bound for `∫ (u · ū)²` and the gain from the linear
terms of a diagonal correction.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- `u - A ξ` is perpendicular to `⟨ξ, a⟩ b`. -/
theorem integral_inner_mul_residual (hu : IsSmoothLink 6 k u) (a : 𝔼 6) (b : 𝔼 k) :
    ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), b⟫ ∂(sphereMeasure (𝔼 6)) = 0 := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u (ξ : 𝔼 6) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have cl : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ * ⟪u ξ, b⟫ : ℝ))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cl.mul (cu.inner continuous_const))
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), a⟫ * ⟪firstHarmonic u (ξ : 𝔼 6), b⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cl.mul (cA.inner continuous_const))
  have h1 := sphere_integral_inner_mul_inner hu.contDiffOn a b
  have h2 := sphere_inner_moment 6 a ((firstHarmonic u).adjoint b)
  simp only [ContinuousLinearMap.adjoint_inner_right] at h2
  simp only [inner_sub_left, mul_sub]
  rw [integral_sub i1 i2, h1, h2, sub_self]

/-- `∫ |u - A ξ|² = 1 - s`. -/
theorem integral_normSq_residual (hu : IsSmoothLink 6 k u) :
    ∫ ξ, ‖u ξ - firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = 1 - firstHarmonicMass u := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u (ξ : 𝔼 6) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have cl : ∀ a : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) := fun a =>
    continuous_subtype_val.inner continuous_const
  let c := EuclideanSpace.basisFun (Fin 7) ℝ
  -- the cross term vanishes
  have h1 : ∫ ξ, ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫
      ∂(sphereMeasure (𝔼 6)) = 0 := by
    have hi : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), c i⟫ * ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), firstHarmonic u (c i)⟫ : ℝ))
        (sphereMeasure (𝔼 6)) := fun i => integrable_sphere_of_continuous 6 _
      ((cl (c i)).mul ((cu.sub cA).inner continuous_const))
    have h2 : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪u ξ - firstHarmonic u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ : ℝ))
        = fun ξ : sphere (0 : 𝔼 6) 1 => ∑ i, ⟪(ξ : 𝔼 6), c i⟫
          * ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), firstHarmonic u (c i)⟫ := by
      funext ξ
      have h3 : firstHarmonic u (ξ : 𝔼 6) = ∑ i, ⟪(ξ : 𝔼 6), c i⟫ • firstHarmonic u (c i) := by
        conv_lhs => rw [← c.sum_repr' (ξ : 𝔼 6)]
        simp only [map_sum, map_smul, real_inner_comm (ξ : 𝔼 6)]
      have h4 : ∀ w : 𝔼 k, ⟪w, firstHarmonic u (ξ : 𝔼 6)⟫
          = ∑ i, ⟪(ξ : 𝔼 6), c i⟫ * ⟪w, firstHarmonic u (c i)⟫ := fun w => by
        rw [h3, inner_sum]
        simp only [real_inner_smul_right]
      exact h4 _
    rw [h2, integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_eq_zero fun i _ => integral_inner_mul_residual hu _ _
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * (⟪u ξ - firstHarmonic u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ : ℝ))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul ((cu.sub cA).inner cA))
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cA.norm.pow 2)
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      1 - 2 * (⟪u ξ - firstHarmonic u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := (integrable_const _).sub i1
  have h4 : (fun ξ : sphere (0 : 𝔼 6) 1 => ‖u ξ - firstHarmonic u (ξ : 𝔼 6)‖ ^ 2)
      = fun ξ : sphere (0 : 𝔼 6) 1 =>
        (1 - 2 * ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫)
          - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 := by
    funext ξ
    have h5 : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    rw [@norm_sub_sq_real, h5, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  rw [h4, integral_sub i3 i2, integral_sub (integrable_const _) i1, integral_const_mul, h1]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, sub_zero]
  rfl

/-- `∫ (u · w)² = ∫ (A ξ · w)² + ∫ ((u - A ξ) · w)²`. -/
theorem integral_sq_inner_split (hu : IsSmoothLink 6 k u) (w : 𝔼 k) :
    ∫ ξ, ⟪u ξ, w⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (∫ ξ, ⟪firstHarmonic u (ξ : 𝔼 6), w⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) ∧
    ∫ ξ, ⟪firstHarmonic u (ξ : 𝔼 6), w⟫ * ⟪u ξ, w⟫ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪firstHarmonic u (ξ : 𝔼 6), w⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u (ξ : 𝔼 6) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have cAw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪firstHarmonic u (ξ : 𝔼 6), w⟫ : ℝ) :=
    cA.inner continuous_const
  have crw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫ : ℝ) := (cu.sub cA).inner continuous_const
  have h1 : ∫ ξ, ⟪firstHarmonic u (ξ : 𝔼 6), w⟫ * ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫
      ∂(sphereMeasure (𝔼 6)) = 0 := by
    have h := integral_inner_mul_residual hu ((firstHarmonic u).adjoint w) w
    simpa only [ContinuousLinearMap.adjoint_inner_right] using h
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪firstHarmonic u (ξ : 𝔼 6), w⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cAw.pow 2)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (crw.pow 2)
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪firstHarmonic u (ξ : 𝔼 6), w⟫
      * ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cAw.mul crw)
  have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪firstHarmonic u (ξ : 𝔼 6), w⟫ : ℝ) ^ 2
      + (⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) := i1.add i2
  constructor
  · have h2 : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, w⟫ : ℝ) ^ 2)
        = fun ξ : sphere (0 : 𝔼 6) 1 => (⟪firstHarmonic u (ξ : 𝔼 6), w⟫ ^ 2
          + ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫ ^ 2) + 2 * (⟪firstHarmonic u (ξ : 𝔼 6), w⟫
          * ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫) := by
      funext ξ
      rw [inner_sub_left]; ring
    rw [h2, integral_add i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul, h1]
    ring
  · have h2 : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪firstHarmonic u (ξ : 𝔼 6), w⟫ * ⟪u ξ, w⟫ : ℝ))
        = fun ξ : sphere (0 : 𝔼 6) 1 => ⟪firstHarmonic u (ξ : 𝔼 6), w⟫ ^ 2
          + ⟪firstHarmonic u (ξ : 𝔼 6), w⟫ * ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫ := by
      funext ξ
      rw [inner_sub_left]; ring
    rw [h2, integral_add i1 i3, h1, add_zero]

/-- `∫ (u · w)² ≤ s ∫ (V · w)² + (1 - s) |w|²` and `∫ (V · w) (u · w) = √s ∫ (V · w)²`
(`main.tex` lines 1493–1494 and 1630). -/
theorem integral_sq_link_le (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) (w : 𝔼 k) :
    ∫ ξ, ⟪u ξ, w⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ firstHarmonicMass u * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), w⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + (1 - firstHarmonicMass u) * ‖w‖ ^ 2 ∧
    ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), w⟫ * ⟪u ξ, w⟫ ∂(sphereMeasure (𝔼 6))
      = √(firstHarmonicMass u)
        * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), w⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have hq : 0 < √(firstHarmonicMass u) := Real.sqrt_pos.mpr hs
  have hA : ∀ v, firstHarmonic u v = √(firstHarmonicMass u) • normalizedHarmonic u v := fun v => by
    rw [normalizedHarmonic, smul_apply, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  obtain ⟨h1, h2⟩ := integral_sq_inner_split hu w
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u (ξ : 𝔼 6) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have h3 : ∫ ξ, ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), w⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ (1 - firstHarmonicMass u) * ‖w‖ ^ 2 := by
    rw [← integral_normSq_residual hu, ← integral_mul_const]
    refine integral_mono
      (integrable_sphere_of_continuous 6 _ (((cu.sub cA).inner continuous_const).pow 2))
      (integrable_sphere_of_continuous 6 _ (((cu.sub cA).norm.pow 2).mul continuous_const))
      fun ξ => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (u ξ - firstHarmonic u (ξ : 𝔼 6)) w) 2
    rwa [sq_abs, mul_pow] at h
  have h4 : ∫ ξ, ⟪firstHarmonic u (ξ : 𝔼 6), w⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = firstHarmonicMass u
        * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), w⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    simp only [hA, real_inner_smul_left, mul_pow, Real.sq_sqrt hs.le]
    rw [integral_const_mul]
  constructor
  · rw [h1, h4]
    linarith
  · rw [h4] at h2
    simp only [hA, real_inner_smul_left, mul_assoc] at h2
    rw [integral_const_mul] at h2
    have h5 : √(firstHarmonicMass u) * √(firstHarmonicMass u) = firstHarmonicMass u :=
      Real.mul_self_sqrt hs.le
    refine mul_left_cancel₀ hq.ne' (h2.trans ?_)
    rw [← mul_assoc, h5]

/-- Bessel's inequality for the images of the axes: `∑ (w · V e_i)² / x_i ≤ |w|²`. -/
theorem sum_inner_axis_sq_le (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (w : 𝔼 k) : ∑ i, ⟪w, normalizedHarmonic u (e i)⟫ ^ 2 / x i ≤ ‖w‖ ^ 2 := by
  obtain ⟨hV, hx, -⟩ := normalized_frame hF hs
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ i, (⟪w, normalizedHarmonic u (e i)⟫ / x i)
      • normalizedHarmonic u (e i) := ⟨_, rfl⟩
  have h1 : ⟪w, y⟫ = ∑ i, ⟪w, normalizedHarmonic u (e i)⟫ ^ 2 / x i := by
    rw [hy, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]
    ring
  have h2 : ‖y‖ ^ 2 = ∑ i, ⟪w, normalizedHarmonic u (e i)⟫ ^ 2 / x i := by
    rw [← real_inner_self_eq_norm_sq, hy, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, hV, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rcases eq_or_ne (x i) 0 with h0 | h0
    · rw [h0]; simp
    · field_simp
  have h3 := sq_nonneg ‖w - y‖
  rw [@norm_sub_sq_real, h1, h2] at h3
  linarith

/-- The gain from the terms linear in the correction (`main.tex` lines 2045–2054): for
`x_i p_i = η (1 - x_i)`, `η ≥ 0`, `-∑ p_i ∫ (u · V e_i)² ≥ η (s d - (1 - x_7) (1 - s))`. -/
theorem correction_gain (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {p : Fin 7 → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hdiag : ∀ i, x i * p i = η * (1 - x i)) :
    η * (firstHarmonicMass u * spread x - (1 - x 6) * (1 - firstHarmonicMass u))
      ≤ -∑ i, p i * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  obtain ⟨hV, hx, hsum⟩ := normalized_frame hF hs
  have hq : 0 < √(firstHarmonicMass u) := Real.sqrt_pos.mpr hs
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u (ξ : 𝔼 6) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  rcases eq_or_lt_of_le hη with h0 | h0
  · -- no correction
    rw [← h0, zero_mul]
    refine le_of_eq (neg_eq_zero.mpr (Finset.sum_eq_zero fun i _ => ?_)).symm
    have h1 := hdiag i
    rw [← h0, zero_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have h3 : normalizedHarmonic u (e i) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖_‖), ← real_inner_self_eq_norm_sq, hV,
          ite_eq_left rfl, h2]
      simp [h3]
    · rw [h2, zero_mul]
  have hx0 : ∀ i, 0 < x i := fun i => by
    refine lt_of_le_of_ne (hx i) fun h => ?_
    have h1 := hdiag i
    rw [← h] at h1
    simp only [zero_mul, sub_zero, mul_one] at h1
    exact h0.ne h1
  -- the residual masses
  obtain ⟨r, hr⟩ : ∃ r : Fin 7 → ℝ, r = fun i => ∫ ξ,
      ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), normalizedHarmonic u (e i)⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    ⟨_, rfl⟩
  have hr0 : ∀ i, 0 ≤ r i := fun i => by
    rw [hr]; exact integral_nonneg fun ξ => sq_nonneg _
  have hAe : ∀ i, ∫ ξ, ⟪firstHarmonic u (ξ : 𝔼 6), normalizedHarmonic u (e i)⟫ ^ 2
      ∂(sphereMeasure (𝔼 6)) = firstHarmonicMass u * x i ^ 2 / 7 := fun i => by
    have h1 : ∀ v : 𝔼 6, ⟪firstHarmonic u v, normalizedHarmonic u (e i)⟫
        = √(firstHarmonicMass u) * x i * ⟪v, e i⟫ := fun v => by
      have h2 : firstHarmonic u v = √(firstHarmonicMass u) • normalizedHarmonic u v := by
        rw [normalizedHarmonic, smul_apply, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
      have h3 : ⟪normalizedHarmonic u v, normalizedHarmonic u (e i)⟫ = x i * ⟪v, e i⟫ := by
        conv_lhs => rw [← e.sum_repr' v]
        simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, hV, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, real_inner_comm v]
        ring
      rw [h2, real_inner_smul_left, h3]
      ring
    have h4 := sphere_inner_moment 6 (e i) (e i)
    simp only [← pow_two, real_inner_self_eq_norm_sq, e.norm_eq_one i] at h4
    simp only [h1, mul_pow, Real.sq_sqrt hs.le]
    rw [integral_const_mul, h4]
    norm_num
    ring
  have hY : ∀ i, ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = firstHarmonicMass u * x i ^ 2 / 7 + r i := fun i => by
    rw [(integral_sq_inner_split hu _).1, hAe, hr]
  -- Bessel
  have hB : ∑ i, r i / x i ≤ 1 - firstHarmonicMass u := by
    have hi : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪u ξ - firstHarmonic u (ξ : 𝔼 6), normalizedHarmonic u (e i)⟫ : ℝ) ^ 2 / x i)
        (sphereMeasure (𝔼 6)) := fun i => integrable_sphere_of_continuous 6 _
      ((((cu.sub cA).inner continuous_const).pow 2).div_const _)
    have h1 : ∑ i, r i / x i = ∫ ξ, ∑ i,
        ⟪u ξ - firstHarmonic u (ξ : 𝔼 6), normalizedHarmonic u (e i)⟫ ^ 2 / x i
          ∂(sphereMeasure (𝔼 6)) := by
      rw [integral_finsetSum _ fun i _ => hi i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_div, hr]
    rw [h1, ← integral_normSq_residual hu]
    exact integral_mono (integrable_finsetSum _ fun i _ => hi i)
      (integrable_sphere_of_continuous 6 _ ((cu.sub cA).norm.pow 2))
      fun ξ => sum_inner_axis_sq_le hF hs _
  -- the smallest eigenvalue
  have hx6 : ∀ i, x 6 ≤ x i := fun i => hF.antitone (Fin.le_last i)
  have hx61 : x 6 ≤ 1 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hx6 i
    rw [hsum] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have h1 : ∀ i, -(p i * (firstHarmonicMass u * x i ^ 2 / 7 + r i))
      = η * (firstHarmonicMass u * ((x i - 1) ^ 2 / 7 + (x i - 1) / 7) + (x i - 1) * (r i / x i)) :=
    fun i => by
    have h2 : p i = η * (1 - x i) / x i := by
      rw [eq_div_iff (hx0 i).ne', mul_comm]; exact hdiag i
    have h3 := (hx0 i).ne'
    rw [h2]
    field_simp
    ring
  simp only [hY]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hη
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div]
  have h4 : ∑ i, (x i - 1) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_num
  have h5 : -(1 - x 6) * ∑ i, r i / x i ≤ ∑ i, (x i - 1) * (r i / x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [hx6 i]) ?_
    exact div_nonneg (hr0 i) (hx i)
  have h6 := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ 1 - x 6)
  rw [h4, spread]
  linarith

end HarmonicMap
