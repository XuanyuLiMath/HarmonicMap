module

public import HarmonicMap.SixSphere.MeanEnergy

/-!
# II.1.3 and III.1.3: the constraint on the masses `G_i`

`main.tex` lines 1059–1062. For an orthonormal basis `e` of the source and `G_i = ∫ |Z_{e_i}|²`,
the stress identity (E.3) gives `∑ w_i G_i = 3 E / 7 - (5/2) ∫ |∇u|² P_w` with the quadratic
harmonic `P_w = ∑ w_i ⟨ξ, e_i⟩² - 3/7`. The paper states the constraint for the sum of four
entries; the form with weights is what the comparison uses.
-/

open MeasureTheory Metric MvPolynomial
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The second derivative of the square of a linear polynomial. -/
theorem pderiv_pderiv_C_mul_sq {σ : Type*} (b : σ) {p : MvPolynomial σ ℝ} {a : ℝ}
    (hp : pderiv b p = C a) (c : ℝ) : pderiv b (pderiv b (C c * p ^ 2)) = C (2 * c * a ^ 2) := by
  have h1 : pderiv b (p ^ 2) = C (2 * a) * p := by
    rw [pow_two, pderiv_mul, hp, mul_comm p, ← add_mul, ← C_add, two_mul]
  rw [pderiv_C_mul, h1, pderiv_C_mul, pderiv_C_mul, hp, ← C_mul, ← C_mul]
  congr 1; ring

/-- The quadratic harmonic `∑ w_i ⟨x, e_i⟩² - (3/7) |x|²` for weights of sum `3`. -/
theorem exists_weighted_quadratic (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {w : Fin 7 → ℝ}
    (hw : ∑ i, w i = 3) :
    ∃ P : MvPolynomial (Fin 7) ℝ, P.IsHomogeneous 2 ∧ ∑ i, pderiv i (pderiv i P) = 0 ∧
      ∀ ξ ∈ sphere (0 : 𝔼 6) 1, eval (fun i => ξ i) P = ∑ i, w i * ⟪ξ, e i⟫ ^ 2 - 3 / 7 := by
  let l : Fin 7 → MvPolynomial (Fin 7) ℝ := fun i => ∑ a, C (e i a) * X a
  have hl : ∀ i, (l i).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun a _ => by
      simpa using (isHomogeneous_C (Fin 7) (e i a)).mul (isHomogeneous_X ℝ a)
  have hdl : ∀ i b, pderiv b (l i) = C (e i b) := by
    intro i b
    classical
    simp only [l, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hel : ∀ i (x : 𝔼 6), eval (fun a => x a) (l i) = ⟪x, e i⟫ := by
    intro i x
    simp only [l, map_sum, map_mul, eval_C, eval_X, PiLp.inner_apply, Real.inner_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨(∑ i, C (w i) * (l i) ^ 2) - C (3 / 7) * ∑ a, X a ^ 2, ?_, ?_, ?_⟩
  · refine IsHomogeneous.sub (IsHomogeneous.sum _ _ _ fun i _ => ?_) ?_
    · simpa using (isHomogeneous_C (Fin 7) (w i)).mul ((hl i).pow 2)
    · have h : (∑ a, X a ^ 2 : MvPolynomial (Fin 7) ℝ).IsHomogeneous 2 :=
        IsHomogeneous.sum _ _ _ fun a _ => by simpa using (isHomogeneous_X ℝ a).pow 2
      simpa using (isHomogeneous_C (Fin 7) (3 / 7 : ℝ)).mul h
  · have h2 : ∀ b, pderiv b (pderiv b (C (3 / 7) * ∑ a, X a ^ 2 : MvPolynomial (Fin 7) ℝ))
        = C (6 / 7) := by
      intro b
      have h3 : ∀ a, pderiv b (X a : MvPolynomial (Fin 7) ℝ) = C (if a = b then 1 else 0) := by
        intro a
        rw [pderiv_X, Pi.single_apply]
        by_cases hab : a = b
        · rw [ite_eq_left hab, ite_eq_left hab, C_1]
        · rw [ite_eq_right hab, ite_eq_right hab, C_0]
      simp only [Finset.mul_sum, map_sum, fun a => pderiv_pderiv_C_mul_sq b (h3 a) (3 / 7)]
      rw [← map_sum]
      congr 1
      simp only [ite_pow, one_pow, zero_pow two_ne_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    simp only [map_sub, h2, map_sum, fun i b => pderiv_pderiv_C_mul_sq b (hdl i b) (w i)]
    have h4 : ∀ i, ∑ b, e i b ^ 2 = 1 := fun i => by
      have h := EuclideanSpace.norm_sq_eq (e i)
      rw [e.norm_eq_one] at h
      simpa using h.symm
    have h5 : ∑ b, (∑ i, 2 * w i * e i b ^ 2 - 6 / 7) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
      simp only [← Finset.mul_sum, h4, mul_one, hw]
      norm_num
    have h6 := congrArg (C : ℝ → MvPolynomial (Fin 7) ℝ) h5
    simpa only [map_sum, map_sub, C_0] using h6
  · intro ξ hξ
    have hn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    have h1 : ∑ a, ξ a ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq ξ
      rw [hn] at h
      simpa using h.symm
    simp only [map_sub, map_sum, map_mul, map_pow, eval_C, eval_X, hel, h1]
    ring

/-- `∫ P² ≤ 8/147` for weights between `0` and `1` of sum `3` (`main.tex` lines 1060–1062). -/
theorem weighted_quadratic_moments (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {w : Fin 7 → ℝ}
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (hw : ∑ i, w i = 3) :
    ∫ ξ, (∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 - 3 / 7) ∂(sphereMeasure (𝔼 6)) = 0 ∧
      ∫ ξ, (∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 - 3 / 7) ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 8 / 147 := by
  have hc : ∀ i, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) := fun i =>
    continuous_subtype_val.inner continuous_const
  have m1 : ∀ i, ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 / 7 := fun i => by
    have h := sphere_inner_moment 6 (e i) (e i)
    rw [e.inner_eq_one] at h
    simp only [← pow_two] at h
    rw [h]; norm_num
  have m2 : ∀ i j, ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (1 + if i = j then 2 else 0) / 63 := fun i j => by
    have h := sphere_inner_sq_mul_inner_sq (d := 6) (e.norm_eq_one i) (e j)
    rw [e.norm_eq_one, e.inner_eq_ite] at h
    push_cast at h
    by_cases hij : i = j
    · rw [ite_eq_left hij]; rw [ite_eq_left hij.symm] at h; linarith
    · rw [ite_eq_right hij]; rw [ite_eq_right (Ne.symm hij)] at h; linarith
  have i1 : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => w i * (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := fun i =>
    integrable_sphere_of_continuous 6 _ (continuous_const.mul ((hc i).pow 2))
  have i2 : ∀ i j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      w i * w j * ((⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2)) (sphereMeasure (𝔼 6)) :=
    fun i j => integrable_sphere_of_continuous 6 _
      (continuous_const.mul (((hc i).pow 2).mul ((hc j).pow 2)))
  have s1 : ∫ ξ, (∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) = 3 / 7 := by
    rw [integral_finsetSum _ fun i _ => i1 i]
    simp only [integral_const_mul, m1]
    rw [← Finset.sum_mul, hw]; norm_num
  have s2 : ∫ ξ, (∑ i, ∑ j, w i * w j * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2))
      ∂(sphereMeasure (𝔼 6)) = (9 + 2 * ∑ i, w i ^ 2) / 63 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j]
    simp only [integral_finsetSum _ fun j _ => i2 _ j, integral_const_mul, m2]
    have h2 : ∀ i, ∑ j, w i * w j * ((1 + if i = j then 2 else 0) / 63)
        = (3 * w i + 2 * w i ^ 2) / 63 := by
      intro i
      have h3 : ∀ j, w i * w j * ((1 + if i = j then (2 : ℝ) else 0) / 63)
          = w i / 63 * w j + if i = j then 2 / 63 * (w i * w j) else 0 := fun j => by
        split_ifs <;> ring
      simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, hw, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      ring
    simp only [h2]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]
    ring
  have hF : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ i, w i * (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_finsetSum _ fun i _ => i1 i
  have hF2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ i, ∑ j,
      w i * w j * ((⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2)) (sphereMeasure (𝔼 6)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j
  refine ⟨?_, ?_⟩
  · rw [integral_sub hF (integrable_const _), s1]; simp
  · have h2 : ∀ ξ : sphere (0 : 𝔼 6) 1, (∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 - 3 / 7 : ℝ) ^ 2
        = (∑ i, ∑ j, w i * w j * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2))
          - (6 / 7 * (∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) - 9 / 49) := by
      intro ξ
      have h3 : (∑ i, ∑ j, w i * w j * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) : ℝ)
          = (∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) * ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h3]; ring
    have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        6 / 7 * (∑ i, w i * (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2) - 9 / 49) (sphereMeasure (𝔼 6)) :=
      (hF.const_mul _).sub (integrable_const _)
    simp only [h2]
    rw [integral_sub hF2 i3, integral_sub (hF.const_mul _) (integrable_const _),
      integral_const_mul, s1, s2]
    have h4 : ∑ i, w i ^ 2 ≤ 3 := by
      rw [← hw]
      exact Finset.sum_le_sum fun i _ => by nlinarith [h0 i, h1 i]
    simp
    linarith

/-- **The constraint on the masses `G_i = ∫ |Z_{e_i}|²`**, in place of the paper's bound for four
entries (`main.tex` lines 1059–1062): for weights `0 ≤ w_i ≤ 1` of sum `3`, `∑ w_i G_i` differs from
`3 E / 7` by at most `(5/2) √(8/147) ‖Π₂ |∇u|²‖`. -/
theorem sum_weight_conformalMass_le_of_six_le (hk : 6 ≤ k) (hu : IsStableLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {w : Fin 7 → ℝ} (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∀ i, w i ≤ 1) (hw : ∑ i, w i = 3) :
    ((∑ i, w i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 3 / 7 * linkEnergy u) ^ 2 * ((63 + 18 * ((k : ℝ) - 6)) / 81)
      ≤ 50 / 147 * ((355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * linkEnergy u
        - (21 + 11 * ((k : ℝ) - 6)) / 81 * linkEnergy u ^ 2) := by
  have hs := hu.toIsSmoothLink
  have hh := hu.harmonic
  have hj : (0 : ℝ) ≤ (k : ℝ) - 6 := sub_nonneg.mpr (by exact_mod_cast hk)
  obtain ⟨P, hP, hP', hPe⟩ := exists_weighted_quadratic e hw
  obtain ⟨m1, m2⟩ := weighted_quadratic_moments e h0 h1 hw
  have hec : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hs.contDiffOn)
  have hc : ∀ i, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) := fun i =>
    continuous_subtype_val.inner continuous_const
  let p : (𝔼 6) → ℝ := fun ξ => ∑ i, w i * ⟪ξ, e i⟫ ^ 2 - 3 / 7
  have hpc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => p ξ :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul ((hc i).pow 2)).sub continuous_const
  set x := ∫ ξ, gradNormSq (homExt u) ξ * p ξ ∂(sphereMeasure (𝔼 6)) with hx
  set N := ∫ ξ, p ξ ^ 2 ∂(sphereMeasure (𝔼 6)) with hN
  have hN0 : 0 ≤ N := integral_nonneg fun ξ => sq_nonneg _
  -- the stress pairing in degree two
  have h2 := sq_harmonic_pairing_le hs hh hP hP' (MvPolynomial.isHomogeneous_zero (Fin 7) ℝ 3)
    (by simp) 1 0
  have h3 : ∀ ξ : sphere (0 : 𝔼 6) 1, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) P = p ξ :=
    fun ξ => hPe ξ ξ.2
  simp only [h3, ← hx, ← hN] at h2
  have h4 : x ^ 2 ≤ 30 / 7 * stressMass u * N := by linarith
  -- the variance
  have h5 : x ^ 2 ≤ (energySq u - linkEnergy u ^ 2) * N := by
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ * p ξ)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (hec.mul hpc)
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => linkEnergy u * p ξ)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul hpc)
    have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (hec.pow 2)
    have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 * linkEnergy u * gradNormSq (homExt u) ξ - linkEnergy u ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ((continuous_const.mul hec).sub continuous_const)
    have e1 : ∫ ξ, (gradNormSq (homExt u) ξ * p ξ - linkEnergy u * p ξ) ∂(sphereMeasure (𝔼 6))
        = x := by
      rw [integral_sub i1 i2, integral_const_mul, m1, mul_zero, sub_zero]
    have e2 : ∫ ξ, (gradNormSq (homExt u) ξ - linkEnergy u) ^ 2 ∂(sphereMeasure (𝔼 6))
        = energySq u - linkEnergy u ^ 2 := by
      have e3 : ∀ ξ : sphere (0 : 𝔼 6) 1, (gradNormSq (homExt u) ξ - linkEnergy u) ^ 2
          = gradNormSq (homExt u) ξ ^ 2
            - (2 * linkEnergy u * gradNormSq (homExt u) ξ - linkEnergy u ^ 2) := fun ξ => by ring
      simp only [e3]
      rw [integral_sub i3 i4, integral_sub ((integrable_sphere_of_continuous 6 _ hec).const_mul _)
        (integrable_const _), integral_const_mul]
      have e4 : ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)) = linkEnergy u := rfl
      rw [e4, energySq]
      simp
      ring
    rw [← e1, ← e2]
    exact sq_integral_le_of_sq_le (i1.sub i2)
      (integrable_sphere_of_continuous 6 _ ((hec.sub continuous_const).pow 2))
      (integrable_sphere_of_continuous 6 _ (hpc.pow 2)) (fun _ => sq_nonneg _)
      (fun _ => sq_nonneg _) fun ξ => le_of_eq (by ring)
  -- `∑ w_i G_i = 3 E / 7 - (5/2) x`
  have h6 : (∑ i, w i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 3 / 7 * linkEnergy u - 5 / 2 * x := by
    have e1 : ∀ i, ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
        = (linkEnergy u - 5 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
            ∂(sphereMeasure (𝔼 6))) / 2 := fun i => by
      have h := conformalField_stress (d := 6) hs hh (e i)
      rw [e.norm_eq_one] at h
      have e4 : ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)) = linkEnergy u := rfl
      rw [e4] at h
      push_cast at h
      linarith
    have e2 : x = (∑ i, w i * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
        ∂(sphereMeasure (𝔼 6))) - 3 / 7 * linkEnergy u := by
      have i1 : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          w i * (gradNormSq (homExt u) ξ * (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2)) (sphereMeasure (𝔼 6)) :=
        fun i => integrable_sphere_of_continuous 6 _
          (continuous_const.mul (hec.mul ((hc i).pow 2)))
      have e3 : ∀ ξ : sphere (0 : 𝔼 6) 1, gradNormSq (homExt u) ξ * p ξ
          = (∑ i, w i * (gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2))
            - 3 / 7 * gradNormSq (homExt u) ξ := fun ξ => by
        simp only [p, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by ring
        · ring
      rw [hx]
      simp only [e3]
      rw [integral_sub (integrable_finsetSum _ fun i _ => i1 i)
        ((integrable_sphere_of_continuous 6 _ hec).const_mul _),
        integral_finsetSum _ fun i _ => i1 i,
        integral_const_mul]
      simp only [integral_const_mul]
      rfl
    have e5 : ∀ i, w i * ((linkEnergy u - 5 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
        ∂(sphereMeasure (𝔼 6))) / 2) = linkEnergy u / 2 * w i - 5 / 2 * (w i * ∫ ξ,
          gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) := fun i => by ring
    simp only [e1, e5]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, e2]
    ring
  have hY := energy_variance_le hk hu
  have hV : 0 ≤ energySq u - linkEnergy u ^ 2 := sub_nonneg.mpr (sq_linkEnergy_le hs.contDiffOn)
  have hZ : 0 ≤ stressMass u := integral_nonneg fun ξ => stressNormSq_nonneg hs ξ.2
  rw [h6]
  have a1 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (21 + 11 * ((k : ℝ) - 6)) / 81)
  have a2 := mul_le_mul_of_nonneg_left h4
    (by positivity : 0 ≤ 7 / 30 * ((180 + 30 * ((k : ℝ) - 6)) / 81))
  have a3 := mul_le_mul_of_nonneg_right hY hN0
  have a4 : 0 ≤ (355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * linkEnergy u
      - (21 + 11 * ((k : ℝ) - 6)) / 81 * linkEnergy u ^ 2 := hY.trans' (by positivity)
  have a5 := mul_le_mul_of_nonneg_left m2 a4
  linarith

/-- The higher-target case of the weighted mass constraint in II.1.3. -/
theorem sum_weight_conformalMass_le (hk : 7 ≤ k) (hu : IsStableLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {w : Fin 7 → ℝ} (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∀ i, w i ≤ 1) (hw : ∑ i, w i = 3) :
    ((∑ i, w i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 3 / 7 * linkEnergy u) ^ 2 * ((63 + 18 * ((k : ℝ) - 6)) / 81)
      ≤ 50 / 147 * ((355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * linkEnergy u
        - (21 + 11 * ((k : ℝ) - 6)) / 81 * linkEnergy u ^ 2) :=
  sum_weight_conformalMass_le_of_six_le (by omega) hu e h0 h1 hw

end HarmonicMap
