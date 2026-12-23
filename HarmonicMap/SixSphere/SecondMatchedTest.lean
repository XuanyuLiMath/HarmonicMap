module

public import HarmonicMap.SixSphere.MatchedTest

/-!
# II.1.3: the second matched test

`main.tex` lines 1131–1172: stability on `Y_{Lξ} + (2/3) C_L - δ P + λ Y_ū`, with free scalars `δ`,
`λ` and `β_i`. The degrees at least two of `u` enter through the lower bound of the current by
degrees (`integral_currentPairing_clm_bounds`).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ}

/-- The form on `Y_{Lξ} + (2/3) C_L`, for `A e_i = √l_i b_i` and `L e_i = β_i A e_i`
(`main.tex` lines 1131–1151). The degrees at least two enter through the lower bound of the current
by degrees. -/
theorem matched_trace_le {u : (𝔼 6) → 𝔼 k} (hk : 4 ≤ k) (hu : IsStableLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {b : Fin 7 → 𝔼 k} (hb : Orthonormal ℝ b)
    {l : Fin 7 → ℝ} (hl : ∀ i, 0 ≤ l i) (hA : ∀ i, firstHarmonic u (e i) = √(l i) • b i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (b i) = √(l i) • e i)
    (β : Fin 7 → ℝ) {L : (𝔼 6) →L[ℝ] 𝔼 k} (hL : ∀ i, L (e i) = β i • firstHarmonic u (e i)) :
    reducedTrace (d := 6) k (hShift 6) u (fun ξ => L ξ) 0
        + 4 / 3 * (9 / 4 * ∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) L ξ
          ∂(sphereMeasure (𝔼 6)))
        + 4 / 9 * reducedTrace (d := 6) k (hShift 6) u (fun _ => 0) L
      ≤ ∑ i, β i ^ 2 * l i * ((1 + 0.75 * k) + (2 * k - 5) / 7 * l i
          + (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + (k - 1) * ⟪sphereAverage u, b i⟫ ^ 2 + (3 * k - 9) * residualMass u (b i)
          + 0.1 * (k - 4) * residualExcess u (b i))
        - (k - 4) / 7 * (∑ i, β i * l i) ^ 2
        - 5.25 * (k - 1) * ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) := by
  have hs := hu.toIsSmoothLink
  have hh := hu.harmonic
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hAA : ∀ i j, ⟪firstHarmonic u (e i), firstHarmonic u (e j)⟫ = if i = j then l i else 0 := by
    intro i j
    rw [hA, hA, real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hb]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, Real.mul_self_sqrt (hl i)]
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero, mul_zero]
  have hLb : ∀ i, L (e i) = (β i * √(l i)) • b i := fun i => by rw [hL, hA, smul_smul]
  have hsq : ∀ i, (β i * √(l i)) ^ 2 = β i ^ 2 * l i := fun i => by
    rw [mul_pow, Real.sq_sqrt (hl i)]
  obtain ⟨-, -, f3⟩ := reducedBilin_matched hs hh L 0 e
  have f4 := (arrayForms_six hs hh k L 0 e).2
  have f5 := (integral_currentPairing_clm_bounds (d := 6) hs.contDiffOn L e).1
  have g1 : ∑ i, ⟪firstHarmonic u (e i), L (e i)⟫ = ∑ i, β i * l i :=
    Finset.sum_congr rfl fun i _ => by rw [hL, real_inner_smul_right, hAA, ite_eq_left rfl]
  have g2 : ∑ i, ∑ j, ⟪L (e i), L (e j)⟫
      * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂(sphereMeasure (𝔼 6))
      = ∑ i, β i ^ 2 * l i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hL, real_inner_smul_left, real_inner_smul_right, hAA, ite_eq_left rfl]
      simp only [real_inner_self_eq_norm_sq]; ring
    · intro j _ hj
      rw [hL, hL, real_inner_smul_left, real_inner_smul_right, hAA, ite_eq_right (Ne.symm hj)]
      ring
    · exact fun h => absurd (Finset.mem_univ i) h
  have g3 : ∑ i, ∑ j, ⟪firstHarmonic u (e i), L (e j)⟫ * ⟪firstHarmonic u (e j), L (e i)⟫
      = ∑ i, β i ^ 2 * l i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hL, real_inner_smul_right, hAA, ite_eq_left rfl]; ring
    · intro j _ hj
      rw [hL, real_inner_smul_right, hAA, ite_eq_right (Ne.symm hj)]; ring
    · exact fun h => absurd (Finset.mem_univ i) h
  have g4 : ∑ i, ‖L (e i)‖ ^ 2 = ∑ i, β i ^ 2 * l i :=
    Finset.sum_congr rfl fun i _ => by
      rw [hLb, norm_smul, hb.1 i, mul_one, Real.norm_eq_abs, sq_abs, hsq]
  have huc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hs.contDiffOn.continuousOn
  have g5 : ∫ ξ, ‖L.adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ∑ i, β i ^ 2 * l i * (⟪sphereAverage u, b i⟫ ^ 2 + l i / 7 + residualMass u (b i)) := by
    have p1 : ∀ y : 𝔼 k, ‖L.adjoint y‖ ^ 2 = ∑ i, β i ^ 2 * l i * ⟪y, b i⟫ ^ 2 := by
      intro y
      rw [← e.sum_sq_norm_inner_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hLb, real_inner_smul_left, Real.norm_eq_abs,
        sq_abs, mul_pow, hsq, real_inner_comm]
    simp only [p1]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, (integral_component_eq (d := 6) hs hh (b i)).1, hA' i, norm_smul,
        mul_pow, e.norm_eq_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hl i)]
      push_cast; ring
    · exact fun i _ => integrable_sphere_of_continuous 6 _
        (continuous_const.mul ((huc.inner continuous_const).pow 2))
  have g6 : ∑' j : ℕ, ((j : ℝ) + 2) * ∑ i, harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, L (e i)⟫)
      ≤ ∑ i, β i ^ 2 * l i * (2 * residualMass u (b i) + 0.1 * residualExcess u (b i)) := by
    have q1 : ∀ i, Summable fun j : ℕ => ((j : ℝ) + 2)
        * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, L (e i)⟫ : ℝ)) := fun i => by
      have h := (summable_nat_add_iff 2).mpr (summable_mul_harmonicComponentSq (d := 6)
        (g := fun ξ => (⟪u ξ, L (e i)⟫ : ℝ)) (ContDiffOn.inner ℝ hs.contDiffOn contDiffOn_const))
      simpa using h
    simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun i _ => q1 i]
    refine Finset.sum_le_sum fun i _ => (tsum_degree_mul_le hs hh (L (e i))).trans (le_of_eq ?_)
    obtain ⟨q2, q3⟩ := residual_smul hs hh (β i * √(l i)) (b i)
    rw [hLb, q2, q3, hsq]; ring
  rw [f4, f3, g2, g5, g4]
  rw [g1, g3] at f5
  have r1 : ∑ i, β i ^ 2 * l i * ((1 + 0.75 * k) + (2 * k - 5) / 7 * l i
          + (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + (k - 1) * ⟪sphereAverage u, b i⟫ ^ 2 + (3 * k - 9) * residualMass u (b i)
          + 0.1 * (k - 4) * residualExcess u (b i))
      = (1 + 0.75 * k) * (∑ i, β i ^ 2 * l i) + (2 * k - 5) / 7 * (∑ i, β i ^ 2 * l i ^ 2)
        + (∑ i, β i ^ 2 * l i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + (k - 1) * (∑ i, β i ^ 2 * l i * ⟪sphereAverage u, b i⟫ ^ 2)
        + (3 * k - 9) * (∑ i, β i ^ 2 * l i * residualMass u (b i))
        + 0.1 * (k - 4) * ∑ i, β i ^ 2 * l i * residualExcess u (b i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have r2 : ∑ i, β i ^ 2 * l i * (⟪sphereAverage u, b i⟫ ^ 2 + l i / 7 + residualMass u (b i))
      = (∑ i, β i ^ 2 * l i * ⟪sphereAverage u, b i⟫ ^ 2) + 1 / 7 * (∑ i, β i ^ 2 * l i ^ 2)
        + ∑ i, β i ^ 2 * l i * residualMass u (b i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have r3 : ∑ i, β i ^ 2 * l i * (2 * residualMass u (b i) + 0.1 * residualExcess u (b i))
      = 2 * (∑ i, β i ^ 2 * l i * residualMass u (b i))
        + 0.1 * ∑ i, β i ^ 2 * l i * residualExcess u (b i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [r3] at g6
  rw [r1, r2]
  push_cast at f5
  have h7 := mul_le_mul_of_nonneg_left (f5.trans' (sub_le_sub_left g6 _)) (sub_nonneg.mpr hk')
  linarith

/-- **The second test**, `Y_{Lξ} + (2/3) C_L - δ P + λ Y_ū`, after the square in `p_L` is completed;
it gives (E.7) after the choice of `δ`, `λ` and `β` (`main.tex` lines 1131–1172). -/
theorem second_test_nonneg {u : (𝔼 6) → 𝔼 k} (hk : 4 ≤ k) (hu : IsStableLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {b : Fin 7 → 𝔼 k} (hb : Orthonormal ℝ b)
    {l : Fin 7 → ℝ} (hl : ∀ i, 0 ≤ l i) (hA : ∀ i, firstHarmonic u (e i) = √(l i) • b i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (b i) = √(l i) • e i)
    (β : Fin 7 → ℝ) (c δ : ℝ) :
    0 ≤ ∑ i, β i ^ 2 * l i * ((1 + 0.75 * k) + (2 * k - 5) / 7 * l i
          + (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + (k - 1) * ⟪sphereAverage u, b i⟫ ^ 2 + (3 * k - 9) * residualMass u (b i)
          + 0.1 * (k - 4) * residualExcess u (b i))
      - (k - 4) / 7 * (∑ i, β i * l i) ^ 2 - 2 * δ * ((21 + 0.25 * k) / 7 * ∑ i, β i * l i)
      + δ ^ 2 * (6.25 * k - ((k : ℝ) - 2) * linkEnergy u)
      - 2 * δ * c * (6.25 * k * ‖sphereAverage u‖ ^ 2)
      + c ^ 2 * (6.25 * ‖sphereAverage u‖ ^ 2 * (1 + 25 * ((k : ℝ) - 1) / 21)) := by
  have hs := hu.toIsSmoothLink
  have hh := hu.harmonic
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨L, hL⟩ := exists_scaled_firstHarmonic (firstHarmonic u) e β
  have hAA : ∀ i, ⟪firstHarmonic u (e i), L (e i)⟫ = β i * l i := by
    intro i
    rw [hL, hA, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hb.1 i, ← mul_assoc (√(l i)), Real.mul_self_sqrt (hl i)]
    ring
  have hT := matched_trace_le hk hu e hb hl hA hA' β hL
  obtain ⟨hY0, hp0, hX⟩ := sq_integral_mean_linear_le hs L
  have hsm := hs.contDiffOn
  have hc : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => sphereAverage u) {0}ᶜ := contDiffOn_const
  have h0 : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => (0 : 𝔼 k)) {0}ᶜ := contDiffOn_const
  have hLs := contDiffOn_homExt_clm (d := 6) L
  have h1 : ContDiffOn ℝ ∞ (homExt fun ξ => L ξ + (2 / 3 : ℝ) • (0 : 𝔼 k)) ({0}ᶜ : Set (𝔼 6)) :=
    hLs.add contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (homExt fun ξ => (L ξ + (2 / 3 : ℝ) • (0 : 𝔼 k)) + c • sphereAverage u)
      ({0}ᶜ : Set (𝔼 6)) := h1.add contDiffOn_const
  have h3 : ContDiffOn ℝ ∞ (homExt fun ξ =>
      ((L ξ + (2 / 3 : ℝ) • (0 : 𝔼 k)) + c • sphereAverage u) + (-δ) • u ξ)
      ({0}ᶜ : Set (𝔼 6)) := h2.add (hsm.const_smul (-δ))
  obtain ⟨f1, f2, -⟩ := reducedBilin_matched hs hh L L e
  obtain ⟨a1, a2, -, a4⟩ := reducedBilin_average hs hh 0
  have a3 := (reducedBilin_average hs hh L).2.2.1
  have f4 := (arrayForms_six hs hh k L 0 e).1
  have h := reducedTrace_nonneg (d := 6) hu h3
    ((((0 : (𝔼 6) →L[ℝ] 𝔼 k) + (2 / 3 : ℝ) • L) + c • 0) + (-δ) • 0)
  rw [reducedTrace_add_smul hsm _ _ _ h2 hsm,
    reducedTrace_add_smul hsm _ _ _ h1 hc,
    reducedTrace_add_smul hsm _ _ _ hLs h0,
    reducedBilin_add_smul_left hsm _ _ _ h1 hc hsm,
    reducedBilin_add_smul_left hsm _ _ _ hLs h0 hsm,
    reducedBilin_add_smul_left hsm _ _ _ hLs h0 hc,
    reducedTrace_self hs hh, a1, a2, f1,
    reducedBilin_comm _ _ _ (fun _ => 0) (fun _ => sphereAverage u), a3,
    reducedBilin_comm _ _ _ (fun ξ => L ξ) (fun _ => sphereAverage u), a4 L,
    reducedBilin_comm _ _ _ (fun ξ => L ξ) u, f4,
    reducedBilin_comm _ _ _ (fun ξ => L ξ) (fun _ => 0), f2] at h
  have hs6 : hShift 6 = 6.25 := by norm_num [hShift]
  simp only [zero_apply, inner_zero_right, Finset.sum_const_zero, hAA, hs6] at h
  rw [hs6] at hT
  have hc2 : 0 ≤ ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  set X := ∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6))
  set p := ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6))
  set m := ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
  -- the square in `p_L`
  have h5 : 12.5 * (c * X) ≤ 5.25 * p + 625 / 84 * (c ^ 2 * (‖sphereAverage u‖ ^ 2 - m)) := by
    have hq := mul_nonneg (sq_nonneg c) hY0
    have h6 : (12.5 * (c * X)) ^ 2
        ≤ (5.25 * p + 625 / 84 * (c ^ 2 * (‖sphereAverage u‖ ^ 2 - m))) ^ 2 := by
      have h7 := mul_le_mul_of_nonneg_left hX (sq_nonneg c)
      nlinarith [sq_nonneg (5.25 * p - 625 / 84 * (c ^ 2 * (‖sphereAverage u‖ ^ 2 - m)))]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h6 (by positivity))
  have h8 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
  have h9 : 0 ≤ ((k : ℝ) - 1) * (c ^ 2 * m) :=
    mul_nonneg (by linarith) (mul_nonneg (sq_nonneg c) hc2)
  linarith

end HarmonicMap
