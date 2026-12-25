module

public import HarmonicMap.SixSphere.SeventhColumn
public import HarmonicMap.SixSphere.SevenScalar
public import HarmonicMap.Link.MeanOfHeight
public import HarmonicMap.SixSphere.EightColumns
public import HarmonicMap.SixSphere.MatchedTest
public import HarmonicMap.SixSphere.NormalizedFrame

/-!
# II.6: the seventh column

`main.tex` lines 2290–2551. Under (E.1), (E.13) and (E.17) the tests (E.20) with seven retained
columns have `H^{[6]}(W) ≥ 0`: in an orthonormal basis of the target with `k - 6` vectors
perpendicular to the range of the first harmonic, each omitted column has at least the energy of its
scalar part (`seventh_column_ge`). The omitted heights need not have mean zero.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The range of the first harmonic has dimension at most seven. -/
theorem finrank_range_firstHarmonic_le {k : ℕ} (u : (𝔼 6) → 𝔼 k) :
    Module.finrank ℝ ↥(firstHarmonic u).range ≤ 7 := by
  have h := LinearMap.finrank_range_le (firstHarmonic u : (𝔼 6) →ₗ[ℝ] 𝔼 k)
  rwa [finrank_euclideanSpace_fin] at h

/-- **Chapter II.6, (E.20).** Under (E.1), (E.13) and (E.17), the seven-column tests have
`H^{[6]}(W) ≥ 0` for `τ = .030`, and for `τ = .0475` if `d < .08`. -/
theorem sevenTest_trace_nonneg {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) (h17 : (sixScalars u x).SpreadBounds)
    {τ : ℝ} (hτ : τ = 0.030 ∨ τ = 0.0475 ∧ spread x < 0.08) :
    0 ≤ testTrace u e x (sevenTest τ x) := by
  obtain ⟨hB, hsB, hx0, hsum, ht, -, -, -, -, hs1, -, -, -, -⟩ := h1
  have hmean := h13.mean_lt
  obtain ⟨hd, hxl, hxu, hZ, hw⟩ := h17
  simp only [sixScalars] at hB hsB hx0 hsum ht hs1 hmean hd hxl hxu
  simp only [SixScalars.w, SixScalars.Z₀, sixScalars] at hZ hw
  have hs : 0 < firstHarmonicMass u := by linarith
  have hul : IsSmoothLink 6 k u := hu.toIsSmoothLink
  obtain ⟨-, hgap, -⟩ := energy_splitting hul
  -- the scalars
  have hs2 : 0.976944 < firstHarmonicMass u := by
    rw [div_lt_iff₀ hs] at hw
    linarith
  have hB2 : ‖sphereAverage u‖ ^ 2 < 0.0036 * firstHarmonicMass u := (div_lt_iff₀ hs).mp hmean
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(firstHarmonicMass u) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ Real.sqrt_pos.mpr hs
  have hσ2 : σ ^ 2 = firstHarmonicMass u := by rw [hσ, Real.sq_sqrt hs.le]
  have hσ1 : σ ≤ 1 := by
    rw [hσ]
    exact Real.sqrt_le_one.mpr (by linarith)
  obtain ⟨Z, hZe⟩ : ∃ Z, Z = (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2)
      / firstHarmonicMass u := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZe]; positivity
  have hZ1 : Z < 0.16 := by rw [hZe]; exact hZ
  have hχ := seven_chi_ge (by linarith) hsB hB ht (by linarith) hZe hZ1 hσ0 hσ2
  have hres : ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 0.02306 := by
    have h2 := sphere_pythagoras 6 u hul.contDiffOn
    rw [sphere_integral_normSq_one 6 k u hul] at h2
    have h3 : (∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = 1 - ‖sphereAverage u‖ ^ 2 - firstHarmonicMass u := by
      have h4 : ∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = firstHarmonicMass u := rfl
      have h5 : ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
          = ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := rfl
      rw [h4, h5] at h2
      linarith
    rw [h3]
    linarith
  -- the matrix `N` in the singular frame
  obtain ⟨hV, -, -⟩ := normalized_frame hF hs
  obtain ⟨hc0, hc1, hcL, hcS, hcx⟩ := seven_coeff_bounds hxl hxu hsum hd hτ
  have hNe : ∀ i, ((normalizedHarmonic u).comp
        (sourceDiag e fun i => (sevenTest τ x).a + (sevenTest τ x).p i)) (e i)
      = (0.6 + τ * (1 / x i - 1)) • normalizedHarmonic u (e i) := fun i => by
    rw [ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul]
    simp only [sevenTest]
    norm_num
  have hN : ∀ i j, ⟪((normalizedHarmonic u).comp
        (sourceDiag e fun i => (sevenTest τ x).a + (sevenTest τ x).p i)) (e i),
      ((normalizedHarmonic u).comp
        (sourceDiag e fun i => (sevenTest τ x).a + (sevenTest τ x).p i)) (e j)⟫
      = if i = j then (0.6 + τ * (1 / x i - 1)) ^ 2 * x i else 0 := fun i j => by
    rw [hNe, hNe, real_inner_smul_left, real_inner_smul_right, hV]
    split_ifs with hij
    · subst hij; ring
    · ring
  have hA : ∀ v, firstHarmonic u v = σ • normalizedHarmonic u v := fun v => by
    rw [normalizedHarmonic, smul_apply, smul_smul, ← hσ, mul_inv_cancel₀ hσ0.ne', one_smul]
  have hp : ∫ ξ, ⟪u ξ, ((normalizedHarmonic u).comp
        (sourceDiag e fun i => (sevenTest τ x).a + (sevenTest τ x).p i)) ξ⟫
      ∂(sphereMeasure (𝔼 6)) = 0.6 * σ := by
    rw [(integral_inner_clm hul hu.harmonic _ e).1]
    have h2 : ∀ i, ⟪firstHarmonic u (e i), ((normalizedHarmonic u).comp
          (sourceDiag e fun i => (sevenTest τ x).a + (sevenTest τ x).p i)) (e i)⟫
        = σ * ((0.6 + τ * (1 / x i - 1)) * x i) := fun i => by
      rw [hNe, hA, real_inner_smul_left, real_inner_smul_right, hV, ite_eq_left rfl]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, hcx]
    push_cast
    ring
  -- the omitted columns
  obtain ⟨b, J, hJ, hbJ⟩ := exists_basis_perp (m := k - 6) (firstHarmonic u).range
    (by have := finrank_range_firstHarmonic_le u; omega)
  have hh : hShift 6 = 6.25 := by norm_num [hShift]
  have hT := testField_eq_columnField u e x (sevenTest τ x)
  have hsm := contDiffOn_columnField hul
    ((normalizedHarmonic u).comp (sourceDiag e fun i => (sevenTest τ x).a + (sevenTest τ x).p i))
    (((sevenTest τ x).c / √(firstHarmonicMass u)) • sphereAverage u)
    ((sevenTest τ x).ℓ • (normalizedHarmonic u).adjoint (sphereAverage u))
    ((sevenTest τ x).χ₀ (sixScalars u x))
  rw [testTrace]
  refine reducedTrace_nonneg_of_omitted hu (hT ▸ hsm) _ b J
    (by rw [hJ, Nat.cast_sub (by omega)]; norm_num [sevenTest]) fun α hα => ?_
  have hperp := (Submodule.mem_orthogonal _ _).mp (hbJ α hα)
  have hb1 : ∀ v, ⟪firstHarmonic u v, b α⟫ = 0 := fun v => hperp _ ⟨v, rfl⟩
  have hb2 : ∀ v, ⟪normalizedHarmonic u v, b α⟫ = 0 := fun v => by
    rw [normalizedHarmonic, smul_apply, real_inner_smul_left, hb1, mul_zero]
  have hL : (testMatrix u e (sevenTest τ x)).adjoint (b α) = 0 := by
    refine ext_inner_left ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, testMatrix, ContinuousLinearMap.comp_apply, hb2,
      inner_zero_right]
  have hcol : arrayColumn u (testField u e x (sevenTest τ x)) (testMatrix u e (sevenTest τ x)) (b α)
      = fun ξ => ⟪u ξ, testField u e x (sevenTest τ x) ξ⟫ • b α
          - ⟪u ξ, b α⟫ • testField u e x (sevenTest τ x) ξ := by
    funext ξ
    rw [arrayColumn, hL, conformalField, map_zero, add_zero]
  rw [hcol, hT, hh]
  have hσρ : √(firstHarmonicMass u) = σ := hσ.symm
  have hw2 : ‖((sevenTest τ x).c / √(firstHarmonicMass u)) • sphereAverage u‖ ^ 2
      = 2.4025 * ‖sphereAverage u‖ ^ 2 / firstHarmonicMass u := by
    rw [norm_smul, mul_pow, hσρ, ← hσ2, Real.norm_eq_abs, sq_abs]
    have h2 : ((sevenTest τ x).c / σ) ^ 2 = 2.4025 / σ ^ 2 := by
      simp only [sevenTest]
      rw [div_pow]
      norm_num
    rw [h2]
    ring
  have ha2 : ‖(sevenTest τ x).ℓ • (normalizedHarmonic u).adjoint (sphereAverage u)‖ ^ 2
      ≤ 1.84 * ‖sphereAverage u‖ ^ 2 := by
    have h2 := normSq_normalizedHarmonic_adjoint_le hF hs (hx0 0) (sphereAverage u)
    simp only [sevenTest, one_smul]
    exact h2.trans (mul_le_mul_of_nonneg_right (hxu 0).le hB)
  refine seventh_column_ge (σ := σ) (Z := Z) hul hu.harmonic (b.orthonormal.1 α) (fun v => ?_) hb1
    hN hc0 hc1 hcL hcS hσ0 hσ1 (by rw [hσ2]; exact hs2.le) hp hres ?_ ?_ ?_ ?_ ?_ hZ0 hZ1.le ?_ ?_
  · rw [ContinuousLinearMap.comp_apply]
    exact hb2 _
  · linarith
  · rw [hw2, div_le_iff₀ hs]
    linarith
  · rw [hw2]
    have h2 : 2.4025 * ‖sphereAverage u‖ ^ 2
        ≤ 2.4025 * ‖sphereAverage u‖ ^ 2 / firstHarmonicMass u := by
      rw [le_div_iff₀ hs]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    linarith
  · rw [real_inner_smul_left, hσρ]
    simp only [sevenTest]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hσρ]
    simp only [sevenTest]
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ0]
    have h2 : 0.0056 * σ * σ = 0.0056 * firstHarmonicMass u := by rw [← hσ2]; ring
    rw [h2]
    linarith
  · refine hχ.trans (le_of_eq ?_)
    simp only [TestCoeffs.χ₀, TestCoeffs.C₁, TestCoeffs.Pc, TestCoeffs.Dp, TestCoeffs.Dc, sevenTest,
      sixScalars, hσρ]
    congr 1
    · ring
    · ring
  · intro T h G H hsp hG hH hG2 hH2
    have h2 := mean_height_sq_le hul hu.harmonic hs hV hxl (sum_inv_le hxl hsum hd) hb1 hsp hG hH
      hG2 hH2
    have h3 : linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2) = Z * firstHarmonicMass u := by
      rw [hZe, div_mul_cancel₀ _ hs.ne']
      ring
    rw [h3] at h2
    refine le_of_mul_le_mul_left ?_ hs
    linarith

end HarmonicMap
