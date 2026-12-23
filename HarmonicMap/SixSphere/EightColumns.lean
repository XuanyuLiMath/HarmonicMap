module

public import HarmonicMap.SixSphere.FirstColumn
public import HarmonicMap.SixSphere.InitialBounds

/-!
# II.2: reducing the number of columns

`main.tex` lines 1210–1336. Under the bounds (E.1) the test (E.10) with eight retained columns has
`H^{[7]}(W) ≥ 0`: in an orthonormal basis of the target with `k - 7` vectors perpendicular to the
range of the first harmonic and to the mean, each omitted column has at least the energy of its
scalar part (`first_column_ge`).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `diag (c) ξ = c ξ` for a constant multiplier. -/
theorem sourceDiag_const (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 7)) : sourceDiag e (fun _ => c) v = c • v := by
  simp only [sourceDiag, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ← Finset.smul_sum]
  exact congrArg _ (e.sum_repr' v)

/-- In a singular frame `|V v|² ≤ x₁ |v|²`. -/
theorem normSq_normalizedHarmonic_le {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
    {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (v : EuclideanSpace ℝ (Fin 7)) : ‖normalizedHarmonic u v‖ ^ 2 ≤ x 0 * ‖v‖ ^ 2 := by
  have h1 : ‖firstHarmonic u v‖ ^ 2 = ∑ i, firstHarmonicMass u * x i * ⟪e i, v⟫ ^ 2 := by
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hF.inner_firstHarmonic, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h2 : ‖firstHarmonic u v‖ ^ 2 ≤ firstHarmonicMass u * (x 0 * ‖v‖ ^ 2) := by
    rw [h1, ← e.sum_sq_inner_right v, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF.antitone (Fin.zero_le i))
      (sq_nonneg _)) hs.le
  rw [normalizedHarmonic, smul_apply, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow,
    sq_abs, Real.sq_sqrt hs.le, inv_mul_le_iff₀ hs]
  exact h2

/-- `|Vᵗ w|² ≤ x₁ |w|²`. -/
theorem normSq_normalizedHarmonic_adjoint_le
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (hx : 0 ≤ x 0) (w : 𝔼 k) :
    ‖(normalizedHarmonic u).adjoint w‖ ^ 2 ≤ x 0 * ‖w‖ ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = (normalizedHarmonic u).adjoint w := ⟨_, rfl⟩
  have h1 : ‖a‖ ^ 2 = ⟪normalizedHarmonic u a, w⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [ha]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have h2 : (‖a‖ ^ 2) ^ 2 ≤ ‖a‖ ^ 2 * (x 0 * ‖w‖ ^ 2) := by
    have h3 := pow_le_pow_left₀ (sq_nonneg _) (h1.le.trans (real_inner_le_norm _ _)) 2
    have h4 := mul_le_mul_of_nonneg_right (normSq_normalizedHarmonic_le hF hs a) (sq_nonneg ‖w‖)
    rw [mul_pow] at h3
    linarith
  rw [← ha]
  rcases eq_or_lt_of_le (sq_nonneg ‖a‖) with h0 | h0
  · rw [← h0]; exact mul_nonneg hx (sq_nonneg _)
  · rw [pow_two (‖a‖ ^ 2)] at h2
    exact le_of_mul_le_mul_left h2 h0

/-- `∑ |V eᵢ|² = 7`. -/
theorem sum_normSq_normalizedHarmonic (hs : 0 < firstHarmonicMass u) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin 7))) :
    ∑ i, ‖normalizedHarmonic u (e i)‖ ^ 2 = 7 := by
  have h1 := integral_normSq_clm (d := 6) (firstHarmonic u) e
  have h2 : ∫ ξ, ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = firstHarmonicMass u := rfl
  rw [h2] at h1
  simp only [normalizedHarmonic, smul_apply, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs,
    inv_pow, sq_abs, Real.sq_sqrt hs.le, ← Finset.mul_sum]
  push_cast at h1
  rw [inv_mul_eq_iff_eq_mul₀ hs.ne']
  linarith

/-- The span of the range of the first harmonic and of the mean has dimension at most eight. -/
theorem finrank_harmonic_range_le (u : (𝔼 6) → 𝔼 k) :
    Module.finrank ℝ ↥((firstHarmonic u).range ⊔ Submodule.span ℝ {sphereAverage u}) ≤ 8 := by
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (firstHarmonic u).range
    (Submodule.span ℝ {sphereAverage u})
  have h2 : Module.finrank ℝ (firstHarmonic u).range ≤ 7 := by
    have h := LinearMap.finrank_range_le (firstHarmonic u : (𝔼 6) →ₗ[ℝ] 𝔼 k)
    rwa [finrank_euclideanSpace_fin] at h
  have h3 : Module.finrank ℝ (Submodule.span ℝ {sphereAverage u}) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({sphereAverage u} : Set (𝔼 k))
  omega

/-- **Chapter II.2.** Under (E.1), `H^{[7]}(W) ≥ 0` for the test (E.10) with eight retained
columns. -/
theorem firstTest_trace_nonneg {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds) :
    0 ≤ testTrace u e x firstTest := by
  obtain ⟨hB, hsB, hx0, -, ht, heS, hr, hl0, -, hs1, -, hZ, hX, -⟩ := h1
  simp only [SixScalars.eStar, SixScalars.Z₀, sixScalars] at hB hsB hx0 ht heS hr hl0 hs1 hZ hX
  have hs : 0 < firstHarmonicMass u := by linarith
  obtain ⟨-, hgap, -⟩ := energy_splitting hu.toIsSmoothLink
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(firstHarmonicMass u) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.mpr hs
  have hρ2 : ρ ^ 2 = firstHarmonicMass u := by rw [hρ, Real.sq_sqrt hs.le]
  -- the scalars
  have hBt : ‖sphereAverage u‖ ^ 2 < 0.13 * (linkEnergy u - 6) := (div_lt_iff₀ ht).mp heS
  have hZ' := (div_lt_iff₀ hs).mp hZ
  have h1B : 0 < 1 - ‖sphereAverage u‖ ^ 2 := by linarith
  have hr' : linkEnergy u < 22 / 3 * (1 - ‖sphereAverage u‖ ^ 2) := by
    have h : (linkEnergy u - 6 + 6) / (1 - ‖sphereAverage u‖ ^ 2) < 22 / 3 := by linarith
    rw [div_lt_iff₀ h1B] at h
    linarith
  have hχ := first_chi_ge hs1 hsB hB ht hBt (by linarith) (by linarith) hρ0 hρ2
  have hm1 : ‖sphereAverage u‖ ^ 2 / firstHarmonicMass u < 0.117 := by
    rw [div_lt_iff₀ hs]; linarith
  have hσ1 : (ρ⁻¹) ^ 2 ≤ 1.3176 := by
    rw [inv_pow, hρ2]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  -- the matrices
  have hV : ∀ (p : Fin 7 → ℝ), p = (fun _ => 0.5) → ∀ v,
      ((normalizedHarmonic u).comp (sourceDiag e p)) v = (0.5 : ℝ) • normalizedHarmonic u v := by
    rintro p rfl v
    rw [ContinuousLinearMap.comp_apply, sourceDiag_const, map_smul]
  have p1 : (fun i => firstTest.a + firstTest.p i) = fun _ => (0.5 : ℝ) := by
    funext i; norm_num [firstTest]
  have p2 : (fun i => firstTest.b + firstTest.kZ * firstTest.p i) = fun _ => (0.5 : ℝ) := by
    funext i; norm_num [firstTest]
  obtain ⟨b, J, hJ, hbJ⟩ := exists_basis_perp (m := k - 7)
    ((firstHarmonic u).range ⊔ Submodule.span ℝ {sphereAverage u})
    (by have := finrank_harmonic_range_le u; omega)
  have hh : hShift 6 = 6.25 := by norm_num [hShift]
  have hT := testField_eq_columnField u e x firstTest
  have hsm := contDiffOn_columnField hu.toIsSmoothLink
    ((normalizedHarmonic u).comp (sourceDiag e fun i => firstTest.a + firstTest.p i))
    ((firstTest.c / √(firstHarmonicMass u)) • sphereAverage u)
    (firstTest.ℓ • (normalizedHarmonic u).adjoint (sphereAverage u))
    (firstTest.χ₀ (sixScalars u x))
  rw [testTrace]
  refine reducedTrace_nonneg_of_omitted hu (hT ▸ hsm) _ b J
    (by rw [hJ, Nat.cast_sub hk]; norm_num [firstTest]) fun α hα => ?_
  have hperp := (Submodule.mem_orthogonal _ _).mp (hbJ α hα)
  have hb0 : ⟪sphereAverage u, b α⟫ = 0 :=
    hperp _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hb1 : ∀ v, ⟪firstHarmonic u v, b α⟫ = 0 := fun v =>
    hperp _ (Submodule.mem_sup_left ⟨v, rfl⟩)
  have hb2 : ∀ v, ⟪normalizedHarmonic u v, b α⟫ = 0 := fun v => by
    rw [normalizedHarmonic, smul_apply, real_inner_smul_left, hb1, mul_zero]
  have hL : (testMatrix u e firstTest).adjoint (b α) = 0 := by
    refine ext_inner_left ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, testMatrix, hV _ p2, real_inner_smul_left, hb2,
      mul_zero, inner_zero_right]
  have hcol : arrayColumn u (testField u e x firstTest) (testMatrix u e firstTest) (b α)
      = fun ξ => ⟪u ξ, testField u e x firstTest ξ⟫ • b α
          - ⟪u ξ, b α⟫ • testField u e x firstTest ξ := by
    funext ξ
    rw [arrayColumn, hL, conformalField, map_zero, add_zero]
  rw [hcol, hT, hh]
  have hσρ : √(firstHarmonicMass u) = ρ := hρ.symm
  have hxB : ‖(normalizedHarmonic u).adjoint (sphereAverage u)‖ ^ 2
      ≤ 2.16 * (‖sphereAverage u‖ ^ 2 / firstHarmonicMass u) := by
    refine (normSq_normalizedHarmonic_adjoint_le hF hs (hx0 0) _).trans ?_
    have h : x 0 * ‖sphereAverage u‖ ^ 2 = firstHarmonicMass u * x 0
        * (‖sphereAverage u‖ ^ 2 / firstHarmonicMass u) := by field_simp
    rw [h]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine first_column_ge (X := x 0) (m := ‖sphereAverage u‖ ^ 2 / firstHarmonicMass u) (σ := ρ⁻¹)
    hu.toIsSmoothLink hu.harmonic _ _ _ (b.orthonormal.1 α) (fun v => ?_) ?_ hb0 hb1 ?_
    (fun v => ?_) hX.le (fun v => ?_) ?_ ?_ (by positivity) hm1 ?_ (by positivity) hσ1
  · rw [hV _ p1, real_inner_smul_left, hb2, mul_zero]
  · rw [real_inner_smul_left, hb0, mul_zero]
  · simp only [hV _ p1, norm_smul, mul_pow, ← Finset.mul_sum]
    have h := sum_normSq_normalizedHarmonic hs (EuclideanSpace.basisFun (Fin 7) ℝ)
    simp only [EuclideanSpace.basisFun_apply] at h
    rw [h]
    norm_num
  · rw [hV _ p1, norm_smul, mul_pow]
    have h := normSq_normalizedHarmonic_le hF hs v
    norm_num
    linarith
  · rw [hV _ p1, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, hσρ]
    simp only [firstTest]
    ring
  · rw [norm_smul, mul_pow, hσρ, ← hρ2]
    simp only [firstTest, Real.norm_eq_abs, sq_abs]
    ring
  · simpa only [firstTest, one_smul] using hxB
  · refine hχ.trans (le_of_eq ?_)
    simp only [TestCoeffs.χ₀, TestCoeffs.C₁, TestCoeffs.Pc, TestCoeffs.Dp, TestCoeffs.Dc, firstTest,
      sixScalars, hσρ]
    congr 1
    · ring
    · ring

end HarmonicMap
